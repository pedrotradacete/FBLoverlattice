# Formalisation of `paper.tex`

Phase II is complete for the scope amended by the user's instruction to replace
the general norm identity and function-model isometry by norm equivalence and
a bounded lattice isomorphism. The scope includes the entire local library,
all construction fields and required helper lemmas. Phase I covered all
**33 numbered items**, with
211 explicit declarations, 115 theorem statements and **154 source proof
placeholders** across seven modules. These historical counts describe the
starting interface; the generated register below tracks the current source.

There are **no remaining proof placeholders or unfinished transitive
dependencies**. Of the original 154 obligations, **152 are proved with their
original statements**. The two remaining exact representation claims were
explicitly replaced, as authorized by the user, and both corrected statements
are now proved. This is not a proof of the removed general norm identity.
The current library has 443 explicit declarations, including 302 theorems
and three local instances previously omitted by the source inventory.
Corollary 3.3 uses the author's clarified strong Nakano property: a uniform
constant controls the norm of an upper bound for each directed positive family.

## Module layout

The 44 mathematical modules are grouped by topic under `FBLOverLattice/`.
`import FBLOverLattice` loads the complete library. For a focused import, use
the topic-qualified module name, for example
`import FBLOverLattice.Representation.NormEquivalence` or
`import FBLOverLattice.Order.Nakano`.

| Folder | Modules | Contents |
| --- | ---: | --- |
| [Construction](FBLOverLattice/Construction) | 3 | Ell-one extension, quotient construction and universal property, finite expressions |
| [Lattice](FBLOverLattice/Lattice) | 3 | Scalar separation, finite-target extensions, powerset retractions |
| [Representation](FBLOverLattice/Representation) | 7 | Character space, norm equivalence and continuity, function and boundary models, canonical range |
| [Norms](FBLOverLattice/Norms) | 11 | Scalar norm detection, exact norms for finite lattices and chains, finite retractions and canonical reduction; the five cube modules are in `Norms/Cube/` |
| [Order](FBLOverLattice/Order) | 7 | Principal ideals, strong units, Nakano property, quasi-interior points, bands and dual paths |
| [Density](FBLOverLattice/Density) | 6 | Density character, order density, bounded supports and lattice approximation |
| [Operators](FBLOverLattice/Operators) | 4 | Induced and general operators, Tietze extension, opposite lattices and canonical-image projections |
| [Examples](FBLOverLattice/Examples) | 1 | Powerset, adjoined-bottom, diamond and five-point examples |
| [Results](FBLOverLattice/Results) | 2 | Collected statements of Sections 3–6 and further assertions used by the paper |

The reorganization changes module paths and imports only; declaration namespaces,
statements, proofs and doc-comments are preserved. The root import reaches every
module, and all project imports resolve to source files with no dependency cycles.
Both source audits search the folders recursively. The obligation inventory uses
relative paths so modules such as `Construction/Basic.lean` and
`Operators/Basic.lean` remain distinguishable.

## Documentation and BanLat reuse

All **443 explicit declarations** have explanatory `/-- ... -/` doc-comments,
including private helpers and anonymous/local instances. This pass added 197
missing comments and expanded comments that previously only cited a numbered
result. Lean's elaborated environment also contains 443 attached project
docstrings. `python3 scripts/audit_docstrings.py` checks source coverage and
fails on missing or empty declaration comments. Compiler-generated declarations
and local proof terms are not separate documentation targets.

A subsequent reference pass added or refined paper-number citations in 99
comments across 20 modules, including the supporting implementations of the
numbered results. Proof steps, consequences and separate implications are
identified explicitly. This pass changes comments only; all Lean code is
unchanged from the organized source tree.

The review used the pinned BanLat revision recorded below. The following
simplifications preserve every declaration's name, statement and assumptions:

| Module | Simplification |
| --- | --- |
| `Order/PrincipalIdeal.lean` | Replace the direct Cauchy-sequence proof by BanLat's `isUniformlyCompleteVectorLattice_of_banachLattice` and `complete_principal`. The zero ideal is handled separately; an isometry between the gauges of `e` and `abs e` covers arbitrary generators. |
| `Norms/LatticeExpressions.lean` | Use BanLat's `VectorSublattice.subtype` for the principal-ideal inclusion. Use Mathlib's `norm_sup_le_add`, available through BanLat's normed-lattice instances, for the endpoint norm bound. |
| `Representation/CanonicalRange.lean`, `Operators/Basic.lean` | Use BanLat's `VecLatHom.ofIsVecLatHom`, `comp` and `isVecLatHom` instead of reconstructing the composition laws. |
| `Operators/Basic.lean` | Replace a second dense-equality-locus argument by the existing `hom_ext`, whose free-set proof uses BanLat's universal property. |

`PrincipalGauge` remains a separate type so its gauge topology is distinguished
from the ambient subtype topology. The lattice-specific quotient, bounded
character space, admissible-family norm and comparison proofs remain necessary:
BanLat's free object over a normed vector space does not directly replace these
constructions. In particular, no general exact norm identity is reintroduced.
The operator lemmas assume nonemptiness only where needed. The compact-space
extension step for Remark 7.4 lives in [Operators/Tietze.lean](FBLOverLattice/Operators/Tietze.lean),
which imports Mathlib's Tietze theorem using Lean's module system.

## Phase II proof register

| Group | Status | Main dependencies and next action |
| --- | --- | --- |
| `Construction/Basic.lean`, `Construction/EllOne.lean` | Complete and axiom-audited | Bounded ℓ¹ extension, BanLat FBL universal property, closed ideal quotient; principal results use only `propext`, `Classical.choice`, `Quot.sound` |
| `Lattice/Separation.lean` | Checked, no source holes | Mathlib `DistribLattice.prime_ideal_of_disjoint_filter_ideal`; produces `[0,1]`-valued separating lattice homomorphisms |
| `Density/DenseSublattice.lean` | Checked, no source holes | Uniform approximation by a dense sublattice, subtraction of constants, positive part; proves both versions of Lemma 4.7 |
| `Order/OrderUnitNorm.lean` | Checked, no source holes | BanLat principal gauge norm and automatic continuity of positive operators; proves uniform norm domination by a strong unit |
| `Density/StoneWeierstrass.lean` | Checked, no source holes | Mathlib finite-cover lattice approximation argument specialized to one target |
| `Representation/NormEquivalence.lean` | Complete for the corrected statement | `norm_equiv_freeNorm` proves `freeNorm (repr f) ≤ ‖f‖ ≤ 2 * freeNorm (repr f)` from the independent uniform-norm estimate and single-character admissibility |
| `Representation/FunctionModel.lean` | Complete for the corrected statement | `exists_functionModel_isomorphism` gives the canonical `VecLatEquiv`, contractive forward and bounded by two in reverse; closed range follows from the lower norm bound |
| `Operators/Basic.lean`, `Operators/Opposite.lean`, `Operators/Tietze.lean` | Complete and axiom-audited | Induced quotient maps, clamping, opposite isometry, Phi identities, boundary criterion via Tietze extension |
| `Results/Structure.lean` | Complete and axiom-audited | All numbered structural statements proved, including the clarified Corollary 3.3 |
| `Examples/Paper.lean` | Complete and axiom-audited | Restriction norm comparison, singleton-interval separability, cardinal bounds, explicit diamond kernel and five-point order obstruction |
| `Results/Auxiliary.lean` | Complete | Canonical-image isometry, interval projection assertions and all supporting statements proved or moved upstream |
| `Norms/Finite.lean` | Complete and axiom-audited | Exact norm identity for finite lattices, via finite-cube radial extensions, cutoffs and weighted admissible-family estimates |
| `Norms/FiniteRetractions.lean`, `Norms/Chains.lean`, `Lattice/PowersetRetractions.lean` | Complete and axiom-audited | Exact norm for lattices with finite retractions, including all chains and powersets; Example 4.4 no longer depends on the general norm identity |
| `Norms/CanonicalReduction.lean` | Complete and axiom-audited | Preserves the exact admissible-family norm under the canonical distributive image; reduces arbitrary lattices to distributive ones |
| `Lattice/FiniteExtension.lean` | Complete | Compactness and finite-sublattice obstruction for a fixed finite target; this does not give the stronger uniform extension assertion in the cited source |
| Supporting modules | Checked | Density via rational lattice expressions; principal gauge completeness and norming characters; endpoint representation; chain obstruction; connected cozero sets and projection bands; Dini approximation and quasi-interior points |

Apart from the two authorized representation corrections detailed below, the
public mathematical statements and concrete constructions are preserved.
The two Lemma 4.7 declarations moved from `Results/Structure.lean` to the imported
`Density/DenseSublattice.lean` without changing their statements. `PrincipalGauge` is a
type synonym that keeps the principal ideal's gauge topology separate from its
inherited subtype topology; it changes no mathematical data.
The Nakano definition and AM-space lemma moved to `Order/Nakano.lean`, affine dual
paths to `Order/DualPaths.lean`, chain constructions to `Density/Chains.lean`, and
opposite-lattice constructions to `Operators/Opposite.lean` to keep dependencies acyclic.
Their names, types and mathematical data are preserved.

The original representation definitions and independent proofs live in
`Representation/Core.lean`; `Representation/NormEquivalence.lean` now imports `Representation.NormContinuity`
and proves the general norm equivalence. `Representation/CanonicalRange.lean` makes the
canonical distributive image available independently of the comparison theorem.
The earlier Phase II audit compared all 115 original theorem headers against
the starting snapshot. This revision changes exactly two of those claims:
`norm_eq_freeNorm` and `exists_functionModel_isometry`, replacing them with
`norm_equiv_freeNorm` and `exists_functionModel_isomorphism`. The underlying
definitions and norm instances are unchanged.

The detailed per-declaration reconciliation is in
[`docs/phase2-discharged-obligations.md`](docs/phase2-discharged-obligations.md).

## Corrected representation and proof route

The removed unrestricted norm identity is replaced by

```lean
theorem norm_equiv_freeNorm {L : Type u} [Lattice L] [Nonempty L] (f : FBL L) :
    freeNorm (repr f) ≤ ‖f‖ ∧ ‖f‖ ≤ 2 * freeNorm (repr f)
```

`freeNorm_repr_le_norm` supplies the first inequality.
`norm_asContinuousFunction_le_freeNorm` uses one-character admissible families
and the finiteness of the extended norm. The existing
`norm_le_two_norm_asContinuousFunction`, proved using principal ideals and
norming characters, then gives `norm_le_two_freeNorm`. These proofs need no
endpoints and work for every nonempty lattice.

The corrected function-model theorem is

```lean
theorem exists_functionModel_isomorphism (L : Type u) [DistribLattice L] [Nonempty L] :
    ∃ e : VecLatEquiv (FBL L) (FunctionModel L),
      (∀ f φ, (e f).val.val φ = repr f φ) ∧
      (∀ f, ‖e f‖ ≤ ‖f‖) ∧ (∀ g, ‖e.symm g‖ ≤ 2 * ‖g‖)
```

BanLat's `VecLatEquiv` between Banach lattices supplies a continuous linear
equivalence via `VecLatEquiv.toContinuousLinearEquiv`; the displayed bounds
control its operator norm and inverse operator norm. The proof uses
`ContinuousLinearMap.antilipschitz_of_bound` and
`AntilipschitzWith.isClosed_range` to establish closed range from the factor-two
estimate. Density of the generated lattice gives surjectivity, and
`LinearEquiv.ofBijective` constructs the equivalence. Its scalar formula is
unchanged.

The finite, chain, powerset and finite-retraction exact norm theorems remain
proved and unchanged, as do the exact quotient universal property, the
opposite-lattice isometry and the numbered results. The previous obstruction
to the unrestricted proof is retained as historical context in
[`docs/norm-representation-blocker.md`](docs/norm-representation-blocker.md).
The separate local research counterexamples are not formalized or incorporated
as assumptions. Final validation commands and outcomes are recorded below.

## Scope and files

The scope includes every numbered definition, lemma, theorem, proposition,
corollary, example and remark, the concrete constructions in Sections 2–8, and
supporting statements needed by the arguments. The introduction's descriptions
of this paper's results are covered by their later statements. Historical survey
claims about other kinds of free lattices and bibliographic references are
context, not additional results asserted by this interface. The two open
questions remain open and are recorded below.

All local mathematical declarations use the namespace `FBLOverLattice`.

The following table records the **Phase I baseline**, including the original
module paths. These historical paths predate the topic folders described above.

| File | Purpose | Explicit declarations | Theorems | Proof fields | All placeholders |
| --- | --- | ---: | ---: | ---: | ---: |
| `FBLOverLattice/Basic.lean` | Set-free object, relation ideal, quotient, canonical map, universal property | 22 | 8 | 2 | 10 |
| `FBLOverLattice/Representation.lean` | Pointwise dual, evaluation, extended free norm, representation, supports | 31 | 16 | 1 | 17 |
| `FBLOverLattice/FunctionalModel.lean` | Actual homogeneous function lattice and equivalent AM-space model | 22 | 4 | 17 | 21 |
| `FBLOverLattice/Structure.lean` | Strong units, density, order density, bands and quasi-interior points | 41 | 26 | 1 | 27 |
| `FBLOverLattice/Operators.lean` | Induced operators, interval retractions, image factorisation, Phi, opposite lattice | 41 | 26 | 11 | 37 |
| `FBLOverLattice/Examples.lean` | Powerset examples, diamond inclusion and five-point lattice | 35 | 21 | 4 | 25 |
| `FBLOverLattice/Auxiliary.lean` | Additional universal properties and proof constructions from Sections 3–6 | 19 | 14 | 3 | 17 |

`FBLOverLattice.lean` imports the entire library. `lakefile.toml`,
`lean-toolchain` and `lake-manifest.json` make the build reproducible.
`scripts/AuditPhase1.lean` checks the elaborated placeholder types;
`scripts/inventory_phase1.py` audits and regenerates the complete source register
at the end of this report. `scripts/audit_docstrings.py` checks documentation
coverage, including private declarations and local instances.

No Lean project or Git repository existed at the start. The original paper and
both phase instruction files were preserved. Upstream dependency sources were
not edited. No commits, pushes or pull requests were made.

## Exact dependencies

Checked on **2026-11-19**, using the public repository's default-branch HEAD:

| Dependency | Pin |
| --- | --- |
| BanLat | [`ea5bfa5560febeb395d857433acaa8f13324e4bd`](https://github.com/davidmunozlahoz/banlat/commit/ea5bfa5560febeb395d857433acaa8f13324e4bd), public `master` HEAD at the check |
| Mathlib | `v4.35.0`, resolved commit `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Lean | `leanprover/lean4:v4.35.0`, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |

BanLat's own `lean-toolchain` and `lakefile.toml` specify these compatible Lean
and Mathlib versions. The root dependency uses an exact BanLat commit, not a
moving branch. Every transitive revision is recorded in `lake-manifest.json`.

Public-head verification command:

```bash
git ls-remote https://github.com/davidmunozlahoz/banlat.git HEAD refs/heads/main refs/heads/master
```

Both HEAD and `refs/heads/master` returned the pinned BanLat commit.

## Numbered coverage

The following mapping preserves Phase I coverage and records current proof
status. All numbered results have checked proofs with only standard Lean
axioms, including Corollary 3.3. The additional representation claims now use
the proved norm equivalence and bounded function-model isomorphism. Imported
definitions retain their proofs.

Doc-comments use the numbering in the local `paper.tex`. A direct correspondence
names the numbered statement and, where applicable, its part or direction.
Supporting constructions and intermediate assertions identify the proof in which
they occur. Unnumbered background results retain section references; numbers from
cited papers are explicitly attributed to those papers. The two numbered equations
are (1), `eq:FBL-L-norm`, and (2), `eq:phi_T`.

| Paper item and source line | Lean declarations / imported API | Module | Status |
| --- | --- | --- | --- |
| Definition 2.1, 137 | Mathlib `Lattice` | Imported | Existing definition |
| Definition 2.2, 150 | Mathlib `DistribLattice` | Imported | Existing definition |
| Definition 2.3, 163 | Mathlib `LatticeHom` | Imported | Existing definition |
| Definition 2.4, 185 | `FBL`, `delta`, `IsFree`, `exists_unique_lift`, `isFree_delta`, `unique_free` | [Construction.Basic](FBLOverLattice/Construction/Basic.lean), [Results.Auxiliary](FBLOverLattice/Results/Auxiliary.lean) | Defined and proved, including uniqueness and exact extension norm |
| Lemma 3.1, 259 | `strong_separation` | [Results.Structure](FBLOverLattice/Results/Structure.lean) | Proved; the upper bound is part of membership in `Dual` |
| Theorem 3.2, 279 | `strongUnit_iff_endpoints` | [Results.Structure](FBLOverLattice/Results/Structure.lean) | Proved |
| Corollary 3.3, 323 | `PaperStrongNakano`, `strongNakano_iff_endpoints` | [Order.Nakano](FBLOverLattice/Order/Nakano.lean), [Results.Structure](FBLOverLattice/Results/Structure.lean) | Proved using the author's uniform-constant upper-bound interpretation |
| Theorem 4.1, 339 | `density_FBL` | [Results.Structure](FBLOverLattice/Results/Structure.lean) | Proved |
| Remark 4.2, 381 | `separable_iff_countable` | [Results.Structure](FBLOverLattice/Results/Structure.lean) | Proved |
| Proposition 4.3, 392 | `interval_density_bounds` | [Results.Structure](FBLOverLattice/Results/Structure.lean) | Both bounds proved |
| Example 4.4, 427 | `powersetOpen`, `RestrictedContinuous`, `restrictTo`, `powerset_singleton_interval_separable`, restriction and coordinate lemmas | [Examples.Paper](FBLOverLattice/Examples/Paper.lean) | Concrete definitions and proved assertions |
| Remark 4.5, 514 | `powerset_singleton_interval_density`, `powerset_interval_cardinality`, `powerset_infinite_interval_density` | [Examples.Paper](FBLOverLattice/Examples/Paper.lean) | Both density regimes proved |
| Remark 4.6, 527 | `AdjoinedPowerset`, `oldBottom`, `adjoinedCharacter`, `adjoinedIntervalElement`, `adjoined_interval_cardinality`, `adjoined_interval_density`, separation lemmas | [Examples.Paper](FBLOverLattice/Examples/Paper.lean) | Concrete family for every infinite generating type |
| Lemma 4.7, 596 | `orderDense_of_dense_constants`, `isLUB_of_dense_constants` | [Density.DenseSublattice](FBLOverLattice/Density/DenseSublattice.lean) | Both order-density and exact supremum formulations |
| Corollary 4.8, 606 | `orderDense_FVL_of_endpoints` | [Results.Structure](FBLOverLattice/Results/Structure.lean) | Proved |
| Theorem 4.9, 620 | `CountablyOrderBounded`, `orderDense_FVL_of_countablyOrderBounded`, `countablyOrderBounded_of_orderDense_FVL` | [Results.Structure](FBLOverLattice/Results/Structure.lean) | Both directions with their respective hypotheses |
| Lemma 5.1, 724 | `exists_nonconstant_dual_iff` | [Order.DualPaths](FBLOverLattice/Order/DualPaths.lean) | Proved |
| Lemma 5.2, 742 | `punctured_dual_pathConnected` | [Order.DualPaths](FBLOverLattice/Order/DualPaths.lean) | Proved |
| Definition 5.3, 756 | `cozero`, `familyCozero` | [Results.Structure](FBLOverLattice/Results/Structure.lean) | Defined |
| Theorem 5.4, 767 | `projectionBand_trivial` | [Results.Structure](FBLOverLattice/Results/Structure.lean) | Proved using BanLat's `ProjectionBand` |
| Corollary 5.5, 794 | `not_dedekindSigmaComplete`, `not_orderContinuousNorm`, `no_atoms` | [Results.Structure](FBLOverLattice/Results/Structure.lean) | All three conclusions proved |
| Corollary 5.6, 812 | `abs_delta_weakOrderUnit` | [Results.Structure](FBLOverLattice/Results/Structure.lean) | Proved without an extra nontriviality assumption |
| Theorem 6.1, 842 | `Separating`, `quasiInteriorPoint_iff` | [Results.Structure](FBLOverLattice/Results/Structure.lean) | Proved |
| Theorem 7.1, 932 | `dualMap`, `induced`, `induced_repr` | [Operators.Basic](FBLOverLattice/Operators/Basic.lean) | Maps defined and composition formula proved |
| Remark 7.2, 963 | `injective_of_induced_injective`, `diamond_injective_induced_not_injective` | [Operators.Basic](FBLOverLattice/Operators/Basic.lean), [Examples.Paper](FBLOverLattice/Examples/Paper.lean) | Implication and a concrete converse counterexample |
| Theorem 7.3, 968 | `induced_surjective` | [Operators.Basic](FBLOverLattice/Operators/Basic.lean) | Proved |
| Remark 7.4, 1010 | `imageSublattice`, `imageInclusion`, `imageBoundaryMap`, `induced_surjective_iff_image`, `induced_surjective_iff_boundary_injective` | [Operators.Basic](FBLOverLattice/Operators/Basic.lean) | Both equivalences proved with endpoint membership explicit |
| Remark 7.5, 1020 | `Diamond`, `diamondChain`, `diamondInclusion`, `diamondInclusion_not_surjective`, `diamond_dualMap_injective`, `diamond_induced_surjective` | [Examples.Paper](FBLOverLattice/Examples/Paper.lean) | Concrete four-point and three-point lattices |
| Proposition 7.6, 1064 | `phi`, `phi_lattice`, `abs_phi_le_norm`, `phiDual`, `phi_homogeneous`, `repr_eq_comp_phi` | [Operators.Basic](FBLOverLattice/Operators/Basic.lean) | All four parts |
| Proposition 7.7, 1149 | `continuous_phi`, `phi_injective_of_denseRange`, `phiOfEquiv_bijective`, `phiOfEquiv_inverse`, `phi_finite_sum_bound` | [Operators.Basic](FBLOverLattice/Operators/Basic.lean) | All four parts; bijection has the bounded dual codomain |
| Lemma 8.1, 1245 | `oppositeDual`, `oppositeDual_apply` | [Operators.Opposite](FBLOverLattice/Operators/Opposite.lean) | Actual bijection by negation, with formula proved |
| Proposition 8.2, 1286 | `exists_opposite_isometry`, `oppositeIsometry` | [Operators.Opposite](FBLOverLattice/Operators/Opposite.lean) | Existence with composition formula; chosen canonical map |
| Remark 8.3, 1304 | `FivePoint`, `fivePoint_cardinality`, `fivePoint_not_selfDual`, `fivePoint_free_isometric_opposite` | [Examples.Paper](FBLOverLattice/Examples/Paper.lean) | Concrete five-point counterexample |

## Additional constructions and assertions

- Section 2: `EllOne`, `FreeSet`, `setGenerator`, `latticeRelations`,
  `relationIdeal`, `quotientMap` and `FVL` implement the quotient construction.
  `exists_unique_set_lift`, `quotientMap_surjective`,
  `isometry_to_canonical_image` and `distributive_of_delta_injective` capture
  its supporting statements, including the nondistributive case.
- Section 2: `Dual` has the inherited product topology, with a compactness proof
  obligation. `coordinate`, `PositivelyHomogeneous`, `Admissible`, `freeENorm`
  and `freeNorm` encode equation (1), including the possibility of infinity.
  `evalCLM`, `repr` and `asContinuousFunction` provide functional evaluation.
  The representation's norm, order, continuity, injectivity and homogeneity
  are separate theorem obligations.
- Section 2: `finiteHomogeneousSublattice`, `FunctionSpace`,
  `coordinateVector`, `generatedFunctionLattice` and `FunctionModel` implement
  the actual closed function-lattice construction, with pointwise operations
  and the explicit free norm. `exists_functionModel_isomorphism` gives its
  canonical lattice isomorphism with the quotient, with forward bound one
  and inverse bound two.
- Section 3: `endpointUnit`, `Boundary`, `boundaryRestriction`,
  `endpointUnit_strong` and `boundary_representation` encode the recalled
  endpoint C(K) representation. `AMModel` has the actual sup norm;
  `exists_AM_representation` states a lattice isomorphism, not a lattice
  isometry. `norm_comparison` records the uniform/free norm bridge.
  `strongUnit_uniform_generator_bound` isolates a step omitted in the proof.
- Section 4: `generators_separated`, `density_FreeSet`, `FVL_finite_support`,
  `countable_support` and `countable_coordinate_dependence` support the
  cardinal and approximation arguments. The powerset example includes the
  restriction norm, pairwise isometry, values outside the open set and the
  two-coordinate dichotomy.
- Section 4: `intervalSublattice`, `intervalInclusion`, `intervalRetraction`
  and `intervalProjection` contain the actual inclusion and clamping maps.
  The retraction, isometry, idempotence and fixed-point assertions are stated.
  `chainCutDual`, `chainDualCombination`, `orderDensityObstruction`,
  `obstruction_series_summable` and `orderDensityObstruction_properties`
  encode the converse construction for chains.
- Section 5: `affineToConstant`, `familyCozero_repr` and
  `coordinate_zero_empty_interior` state the needed path/cozero ingredients.
- Section 6: `separatingSeries`, `summable_separatingSeries`,
  `separatingSeries_quasiInteriorPoint`, `truncate`,
  `truncate_tendsto_of_strictlyPositive` and `quasiInteriorPoint_repr_pos`
  encode the series and approximation argument in the free norm.
- Sections 7–8: generator agreement, contractivity, composition and identity
  laws for `induced`, and `isometry_of_orderIso`, record the supporting
  functorial properties.

Open questions are **not asserted as theorems**: removing total order from the
converse in Theorem 4.9, and characterising lattices determined up to order
isomorphism/opposite by lattice isometry of their free Banach lattices.

## Representation decisions and fidelity

1. **Real scalars and arbitrary universes.** The source's Banach lattices are
   real. Generating types and operator target types remain universe polymorphic.
   Nonemptiness is explicit wherever required; a supplied lattice element
   already supplies it in several statements. Nontriviality uses `Nontrivial`.
2. **Two concrete models.** The primary `FBL L` is the quotient of BanLat's
   `_root_.FBL (lp (fun _ : L => ℝ) 1)` by the closed ideal generated by the two
   families of lattice relations. Its norm, lattice and Banach structure come
   from the existing quotient API. The alternative `FunctionModel L` is a
   closed vector sublattice of actual functions, with the paper's finite-family
   norm. These norms are compared by inequalities, not identified.
3. **Faithful functional dual.** `Dual L` is a subtype of `L → ℝ` with join/meet
   preservation and `|φ x| ≤ 1`. This is equivalent to homomorphisms into
   `[-1,1]`; the topology is the inherited product topology. It is not the
   norm topology on a space of bounded maps. Compactness is a proof field.
4. **Finite norms.** The supremum in (2.1) is initially `ENNReal`; `toReal` is
   only used as a norm on subtypes certified to have finite extended norm.
   On arbitrary functions `freeNorm` is just a real-valued expression, not
   a claim of finiteness. `Admissible` uses the equivalent pointwise bound
   for every coordinate instead of a potentially empty real supremum.
5. **Universal property and choice.** `lift` is chosen only after the exact
   existence-and-uniqueness theorem, with its exact operator norm. Scalar
   evaluation uses this lift. `oppositeIsometry` is likewise chosen from
   `exists_opposite_isometry`, which specifies the canonical formula. No
   definition is replaced wholesale by `sorry`.
6. **Existing notions.** Strong/weak order units, quasi-interior points,
   vector sublattices, order ideals, bands, atoms and order-continuous norms
   use BanLat. `IsDedekindSigmaComplete` expresses countable conditional
   completeness on the existing order, avoiding an arbitrary replacement
   lattice instance from `Nonempty (SigmaConditionallyCompleteLattice X)`.
7. **Examples.** Powersets are `Set Γ`, adjoining a new bottom is `WithBot`,
   the diamond is `Set Bool`, its chain is the sublattice
   `∅ < {false} < univ`, and the five-point lattice is `WithBot (Set Bool)`.
   Their orders and operations are inherited from existing Mathlib instances.
8. **Indexing and bundles.** Infinite series starting at one use `n+1` with
   `n : ℕ`. Lattice maps use `LatticeHom`; linear lattice maps use `VecLatHom`;
   normed extensions use continuous linear maps with an `IsVecLatHom` proof;
   lattice isometries use `BanachLatEquiv`. The corrected function-model
   identification uses `VecLatEquiv` with explicit norm bounds.

## Source issues and explicit typing clarifications

1. **Corollary 3.3: author clarification applied.** `PaperStrongNakano X` now
   means that there exists a real constant `C ≥ 1` such that every nonempty,
   upward-directed, norm-bounded set `A ⊆ X₊` has a positive upper bound `b`
   satisfying `‖b‖ ≤ C * sup {‖a‖ : a ∈ A}`. The quantifier for `C` precedes
   the quantifier for `A`, so the constant is uniform over all such sets in
   the space. Nonemptiness and norm boundedness make the real supremum of
   the norms well-defined. There is no requirement that `A` have a least
   upper bound in the lattice. Both `strongNakano_iff_endpoints` and
   `paperStrongNakano_iff_strongUnit_AM` use this definition; their Phase I
   proof bodies have now been filled and Corollary 3.3 passes its axiom audit.
   This authorised interpretation replaces the
   literal supremum wording in `paper.tex` and removes the previously reported
   conflict with Corollary 5.5(1). The local paper text itself is unchanged.
2. **Theorem 3.2 proof:** the sentence asserting `|delta_x| ≤ f` simultaneously
   for all generators needs a uniform-bound argument and rescaling of the
   strong unit. `strongUnit_uniform_generator_bound` isolates that obligation;
   the theorem statement is unchanged.
3. **Theorem 6.1 proof:** uniform approximation is used to conclude free-norm
   approximation. `norm_comparison` and
   `truncate_tendsto_of_strictlyPositive` make the required bridge explicit.
   Both bridges have now been proved independently of the exact norm identity.
4. **Theorem 7.1 proof:** a composition operator must have range in the free
   lattice and be bounded before the universal property applies. Here the
   operator is first defined by that property, then its composition formula
   is stated as a theorem.
5. **Propositions 7.6–7.7:** “lattice homomorphism” between Banach lattices is
   interpreted as a **linear** lattice homomorphism, as required by the source's
   operator norm and linear-combination arguments. BanLat supplies its
   continuous linear map. In 7.7(3), bijectivity and inverse identities are
   explicitly on `Dual M` and `Dual L`, not on the entire product `ℝ^L`.
6. **Example 4.4:** the space `X_U` is restricted to continuous functions of
   finite displayed norm, making the intended normed-space meaning precise.
   “Isometric on the interval” is expressed as preservation of pairwise
   distances; it does not incorrectly assert preservation of each element's
   norm under restriction when the interval does not contain zero.
7. Definitions of cozero sets and several auxiliary constructions are harmless
   generalisations to empty sets or arbitrary lattices where the same data
   make sense. Apart from the author's explicit Nakano clarification above,
   numbered results retain the source hypotheses or use a broader valid
   construction; no conclusion is weakened to make it typecheck.
8. **Section 2 representation: authorized correction.** The unrestricted
   norm equality and canonical isometry have been replaced by the uniform
   norm equivalence and canonical lattice isomorphism stated above. The
   quotient norm and finite-family norm retain their original definitions.
   The corrected statements are proved directly from independent estimates;
   no counterexample or unproved approximation assertion is assumed.

## Verified library matches

The following signatures were inspected in the pinned sources and their use
was checked by Lean compilation. Imported theorems need not be reproved.

| API | Installed source | Role |
| --- | --- | --- |
| `_root_.FBL`, `FBL.of`, `FBL.exists_unique_lift`, `FBL.liftContinuousLinearMap`, `FBL.norm_lift` | `BanLat/Free/FBL.lean` | Exact free object over a real normed space; bridge bounded set maps through ell-one |
| `lp`, `lp.single` | `Mathlib/Analysis/Normed/Lp/lpSpace.lean` | Real ell-one space and its unit vectors; `lp.single` requires decidable equality, supplied classically |
| `OrderIdeal.generated`, `OrderIdeal.topologicalClosure` | `BanLat/Substructures/Ideal.lean` | Exact closed ideal of lattice relations |
| `OrderIdeal.mkQVecLatHom`, `quotientNormedAddCommGroup`, `quotientBanachLattice` | `BanLat/Quotient.lean` | Actual quotient structure; derive universal property after killing relations |
| `VectorSublattice.generated`, `topologicalClosure`, `banachLatticeCoe`, `isClosed_topologicalClosure` | `BanLat/Substructures/Sublattice.lean` | Exact algebraic and closed generated sublattices |
| `VecLatHom`, `IsVecLatHom`, `VecLatHom.toContinuousLinearMap`, `VecLatEquiv`, `BanachLatEquiv` | `BanLat/Operators/Hom.lean` | Exact operator/isomorphism bundles and automatic continuity |
| `ContinuousLinearMap.antilipschitz_of_bound`, `AntilipschitzWith.isClosed_range` | `Mathlib/Analysis/Normed/Operator/ContinuousLinearMap.lean`, `Mathlib/Topology/MetricSpace/Antilipschitz.lean` | Closed range from the factor-two lower norm bound; replaces the isometry argument |
| `StrongOrderUnit`, `WeakOrderUnit` | `BanLat/OrderUnit.lean` | Exact definitions used by Sections 3 and 5 |
| `QuasiInteriorPoint`, `quasiInteriorPoint_iff_tendsto_inf`, `mem_closure_principal_iff_tendsto_inf` | `BanLat/QuasiInteriorPoint.lean` | Exact notion and available approximation bridges for Section 6 |
| `IsOrderDense`, `VectorSublattice.IsOrderDense` | `BanLat/OrderDense.lean` | Exact positive-element formulation; 4.7 also has a separate `IsLUB` statement |
| `TopologicalSpace.densityCharacter` | `BanLat/Preliminaries/DensityCharacter.lean` | Exact least-cardinality-of-dense-subset definition |
| `ProjectionBand` | `BanLat/Substructures/Band/BandProjection/Basic.lean` | Exact band decomposition notion |
| `sigmaConditionallyCompleteLatticeOfPosCountableSet` | `BanLat/OrderComplete.lean` | In Corollary 5.5(1), the assumed countable suprema give a local `SigmaConditionallyCompleteLattice` structure on the existing order. |
| `HasPrincipalProjectionProperty.of_isSigmaOrderComplete`, `HasPrincipalProjectionProperty.exists_projectionBand` | `BanLat/Substructures/Band/BandProjection/PPP.lean` | Under that assumption every principal band is a projection band, contradicting Theorem 5.4 for the proper nonzero band generated by one of two disjoint positive elements. |
| `IsOrderContinuousNorm` | `BanLat/OrderContinuous/Basic.lean` | Net-based order continuity on the inherited norm |
| `IsVLAtom` | `BanLat/Atom.lean` | Exact vector-lattice atom notion |
| `AMSpace`, Banach lattice structure on `C(K,ℝ)` | `BanLat/AMSpace/Basic.lean`, `BanLat/Examples/CofK/Basic.lean` | Uniform-norm model and bounded endpoint representation |
| `Sublattice.LatticeHom.range`, `WithBot.distribLattice` | `Mathlib/Order/Sublattice.lean`, `Mathlib/Order/WithBot.lean` | Image lattice and concrete adjoined-bottom examples |

No existing BanLat construction over a generating lattice was found. The local
quotient and functional constructions fill that gap, using the existing
normed-space free object and quotient infrastructure.

## Original Phase II dependency plan

The following was the starting plan. Its groups are now complete under the
authorized correction of the general exact representation claims to norm
equivalence and a bounded lattice isomorphism.

1. Prove the closure and lattice-relation obligations in `Basic`; use the
   ell-one universal property and BanLat's FBL/quotient APIs to establish
   `exists_unique_lift`, uniqueness, generator bounds and density.
2. Prove the dual topology, scalar evaluation, free-norm formula and faithful
   representation. Discharge the explicit algebraic/norm/completeness fields
   in `FunctionalModel`, then prove the two model identifications and norm
   comparison. These are the main shared bottlenecks.
3. Prove `oppositeDual` and the opposite-lattice isometry early: the proof of
   Theorem 3.2 uses the opposite lattice for the missing-minimum case. Prove
   strong separation and uniform control by a strong unit next. For Corollary
   3.3, prove the AM-space helper and transport the uniform-constant Nakano
   property through `exists_AM_representation`, tracking the operator norms
   of the isomorphism and its inverse in the constant.
4. Prove the density estimates and concrete powerset examples. Establish the
   C(K) order-density lemma, the induced interval retraction/isometry, then
   the two directions of Theorem 4.9.
5. Prove the punctured-dual path/cozero statements and use the band API for
   Section 5. Prove the countable-support and truncation ingredients for 6.1.
6. Finish the operator statements, image factorisation, Phi estimates and the
   diamond/five-point examples. The counterexamples have explicit carrier data.

The generated register at the end of this report contains no remaining source
obligations. The removed exact claims are recorded explicitly above.

## Phase II final validation

Commands run on the delivered source:

```bash
lake build
lake env lean scripts/AuditProofs.lean
python3 scripts/audit_docstrings.py
python3 scripts/inventory_phase1.py --write-report
rg -n --hidden --glob '*.lean' --glob '!.lake/**' --glob '!.git/**' --glob '!scripts/Audit*.lean' '\b(sorry|admit)\b|sorryAx' .
```

- `lake build` passed all 3470 jobs. The root import graph covers all 44 library
  modules and the umbrella module. `Operators/Basic.lean` also passes with
  `-DwarningAsError=true`. Other modules still issue import and style warnings.
- Module reorganization: **passed**; all 43 moved module bodies match the
  pre-move snapshot after removing import lines. Every project import resolves
  to a source file, the graph is acyclic, and all documentation links and
  declaration line anchors resolve at their new locations.
- Strict axiom audit: **passed**, exit 0, for **all 762 elaborated project
  declarations**, including private and compiler-generated declarations.
  Both corrected principal results use only `propext`, `Classical.choice`,
  and `Quot.sound`. No project-specific axiom, unfinished transitive proof,
  or synthetic error-recovery term was found.
- The documentation audit passed for **443/443 explicit declarations**.
  A separate Lean environment check confirmed 443 attached docstrings.
- The source inventory found 443 explicit declarations, including
  302 theorems, with **zero source placeholders** and no remaining construction
  proof fields. Source counts include new supporting lemmas and are distinct
  from the original-obligation counts. The inventory includes the three local
  instances in `BasicProofs`.
- Placeholder search: **passed**, exit 1 with no matches. The audit scripts are excluded only
  because they contain the names of forbidden axioms as detection code;
  all mathematical Lean sources, including untracked modules, are included.
- The detailed register reconciles the 136 original declarations: 134 retain
  their statements and proofs, and two have authorized, fully proved
  replacements. The original unrestricted exact statements are not claimed.
- Lean's normal elaboration and lint checks remain enabled, alongside the source
  documentation audit. Dependency pins are unchanged.
- `paper.tex`, `AGENTS_Phase1.md`, and `AGENTS_Phase2.md` remain Git-ignored;
  origin remains the requested GitHub repository. No commit or push was made.

## Phase I baseline validation

Commands run from the project root:

```bash
lake update
lake exe cache get
lake build -q --log-level=info
lake build
lake env lean scripts/AuditPhase1.lean
python3 scripts/inventory_phase1.py --write-report
rg -n --glob '*.lean' '\bsorry\b' FBLOverLattice
```

- Dependency resolution and Mathlib cache retrieval succeeded.
- The full library build passed, including every module imported by the root.
- The semantic Phase I audit checked 321 elaborated project declarations,
  including compiler-generated declarations. It found 136 declarations directly
  containing placeholders, **all proof-typed**, with **no new project axioms,
  no non-proof placeholders and no synthetic error-recovery placeholders**.
- The baseline source audit counted 115 theorem bodies and 39 construction proof
  obligations, totalling 154 `sorry` occurrences. At that stage every new named
  theorem had an explicit `by sorry` body. The current generated register below
  records current source obligations, of which none remain.
- The baseline build had expected `sorry` warnings. Lean also reports module-system migration
  notices on direct Mathlib imports: this BanLat revision uses legacy files,
  which cannot be imported into a `module` file. The local library therefore
  uses the compatible legacy format. No checks or warnings were disabled.
- There was no pre-existing project-specific test or linter command. The
  separate audit script is explicitly checked by `lake env lean`; it is not
  part of the mathematical library's default build target.

To refresh the current register after changing declarations, run
`python3 scripts/inventory_phase1.py --write-report`. The script now supports
both phases, detects private declarations and counts remaining construction
fields separately. Source counts do not substitute for the strict axiom audit.

## Complete proof-obligation register

The table is empty because no source proof placeholders remain. The strict
axiom audit above also rules out unfinished transitive dependencies.

<!-- BEGIN GENERATED OBLIGATIONS -->

Every named declaration below is in `FBLOverLattice`.
All listed obligations remain open. Counts refer to source placeholder
occurrences, not to the number of subgoals a proof may generate.
Absence from this table is not a transitive proof certificate; use the axiom audit.

| File | Declaration | Kind | Obligations | Source lines / fields |
| --- | --- | --- | ---: | --- |

<!-- END GENERATED OBLIGATIONS -->
