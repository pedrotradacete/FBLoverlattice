"""Audit source placeholders during both formalisation phases."""

from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parent.parent
START = "<!-- BEGIN GENERATED OBLIGATIONS -->"
END = "<!-- END GENERATED OBLIGATIONS -->"


def strip_comments(text):
    """Preserve positions while removing nested Lean comments."""
    out = list(text)
    pos, depth = 0, 0
    while pos < len(text):
        if text.startswith("/-", pos):
            depth += 1
            out[pos:pos + 2] = "  "
            pos += 2
        elif depth and text.startswith("-/", pos):
            depth -= 1
            out[pos:pos + 2] = "  "
            pos += 2
        elif depth:
            if text[pos] != "\n":
                out[pos] = " "
            pos += 1
        elif text.startswith("--", pos):
            end = text.find("\n", pos)
            end = len(text) if end == -1 else end
            out[pos:end] = " " * (end - pos)
            pos = end
        else:
            pos += 1
    if depth:
        raise ValueError("Unclosed Lean comment")
    return "".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-report", action="store_true")
    args = parser.parse_args()
    rows, files = [], []
    declaration = re.compile(
        r"^(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
        r"(def|abbrev|theorem|lemma|instance)\b([^\n]*)", re.M)
    for path in sorted((ROOT / "FBLOverLattice").rglob("*.lean")):
        source = path.read_text()
        code = strip_comments(source)
        assert not re.search(r"\b(axiom|opaque|admit|sorryAx|unsafe)\b", code), path
        decls = list(declaration.finditer(code))
        summary = {"file": str(path.relative_to(ROOT)), "declarations": len(decls),
                   "theorems": 0, "proof_fields": 0, "placeholders": 0,
                   "declarations_without_source_placeholders": 0}
        for index, match in enumerate(decls):
            finish = decls[index + 1].start() if index + 1 < len(decls) else len(code)
            body = code[match.start():finish]
            holes = list(re.finditer(r"\bsorry\b", body))
            kind = match.group(1)
            name_match = re.match(r"\s+([A-Za-z_][A-Za-z_0-9']*)", match.group(2))
            line = code.count("\n", 0, match.start()) + 1
            name = name_match.group(1) if name_match else f"anonymous instance at line {line}"
            if kind in ("theorem", "lemma"):
                summary["theorems"] += 1
            else:
                summary["proof_fields"] += len(holes)
            summary["placeholders"] += len(holes)
            if not holes:
                summary["declarations_without_source_placeholders"] += 1
            if holes:
                locations = []
                for hole in holes:
                    hole_line = code.count("\n", 0, match.start() + hole.start()) + 1
                    fragment = source.splitlines()[hole_line - 1].strip()
                    field = re.match(r"([A-Za-z_][A-Za-z_0-9']*)\s*:=", fragment)
                    locations.append(str(hole_line) + (f" ({field.group(1)})" if field else ""))
                rows.append((str(path.relative_to(ROOT / "FBLOverLattice")),
                             name, kind, len(holes), ", ".join(locations)))
        assert summary["placeholders"] == len(re.findall(r"\bsorry\b", code)), path
        files.append(summary)
    totals = {key: sum(item[key] for item in files)
              for key in ("declarations", "theorems", "proof_fields", "placeholders",
                          "declarations_without_source_placeholders")}
    totals["declarations_with_placeholders"] = len(rows)
    print(json.dumps({"totals": totals, "files": files}, indent=2))
    if args.write_report:
        lines = [START, "", "Every named declaration below is in `FBLOverLattice`.",
                 "All listed obligations remain open. Counts refer to source placeholder",
                 "occurrences, not to the number of subgoals a proof may generate.",
                 "Absence from this table is not a transitive proof certificate; use the axiom audit.", "",
                 "| File | Declaration | Kind | Obligations | Source lines / fields |",
                 "| --- | --- | --- | ---: | --- |"]
        lines += [f"| {file} | `{name}` | {kind} | {count} | {locations} |"
                  for file, name, kind, count, locations in rows]
        lines += ["", END]
        report = ROOT / "FORMALIZATION.md"
        text = report.read_text()
        generated = "\n".join(lines)
        if START in text:
            before, rest = text.split(START, 1)
            _, after = rest.split(END, 1)
            text = before + generated + after
        else:
            text = text.rstrip() + "\n\n## Complete proof-obligation register\n\n" + generated + "\n"
        report.write_text(text)


if __name__ == "__main__":
    main()
