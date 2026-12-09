"""Check doc-comment coverage of explicit declarations in the project's Lean sources.

This source audit includes private helpers and anonymous/local instances. Compiler
generated declarations and local proof terms are not separate documentation targets.
It checks that a nonempty /-- ... -/ precedes each declaration, allowing attributes
and ordinary comments between them; mathematical accuracy still requires review.
"""

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DECLARATION = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
    r"(?P<kind>def|abbrev|theorem|lemma|instance|structure|class|inductive|opaque|axiom)\b",
    re.MULTILINE,
)


def mask_comments_and_strings(source):
    """Preserve offsets and line breaks, and record top-level declaration doc-comments."""
    masked = list(source)
    docs = []
    pos = 0
    while pos < len(source):
        start = pos
        if source.startswith("/-", pos):
            is_doc = source.startswith("/--", pos)
            pos += 2
            depth = 1
            while depth and pos < len(source):
                if source.startswith("/-", pos):
                    depth += 1
                    pos += 2
                elif source.startswith("-/", pos):
                    depth -= 1
                    pos += 2
                else:
                    pos += 1
            if depth:
                raise ValueError("Unclosed Lean comment")
            if is_doc:
                docs.append((start, pos, source[start + 3:pos - 2].strip()))
        elif source.startswith("--", pos):
            end = source.find("\n", pos)
            pos = len(source) if end == -1 else end
        elif source[pos] == '"':
            pos += 1
            while pos < len(source):
                if source[pos] == "\\":
                    pos += 2
                elif source[pos] == '"':
                    pos += 1
                    break
                else:
                    pos += 1
        else:
            pos += 1
            continue
        for index in range(start, min(pos, len(source))):
            if source[index] != "\n":
                masked[index] = " "
    return "".join(masked), docs


def declarations(path):
    """Return declaration locations and attached documentation for one source file."""
    source = path.read_text()
    code, docs = mask_comments_and_strings(source)
    result = []
    for match in DECLARATION.finditer(code):
        attached = next((doc for doc in reversed(docs) if doc[1] <= match.start()), None)
        documented = bool(attached and attached[2] and
                          not code[attached[1]:match.start()].strip())
        name = re.match(r"\s+([^\s:({\[]+)", code[match.end():])
        result.append({
            "line": source.count("\n", 0, match.start()) + 1,
            "kind": match.group("kind"),
            "name": name.group(1) if name else "<anonymous>",
            "documented": documented,
        })
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="Print counts and missing locations as JSON")
    args = parser.parse_args()
    paths = [ROOT / "FBLOverLattice.lean", *sorted((ROOT / "FBLOverLattice").rglob("*.lean")),
             *sorted((ROOT / "scripts").rglob("*.lean"))]
    total = 0
    missing = []
    for path in paths:
        entries = declarations(path)
        total += len(entries)
        missing.extend({"file": str(path.relative_to(ROOT)), **entry}
                       for entry in entries if not entry["documented"])
    if args.json:
        print(json.dumps({"declarations": total, "documented": total - len(missing),
                          "missing": missing}, indent=2))
    else:
        for entry in missing:
            print(f"{entry['file']}:{entry['line']}: missing doc-comment on "
                  f"{entry['kind']} {entry['name']}")
        print(f"Doc-comment audit: {total - len(missing)}/{total} explicit declarations documented.")
    raise SystemExit(bool(missing))


if __name__ == "__main__":
    main()
