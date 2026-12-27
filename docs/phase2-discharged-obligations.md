# Phase II discharged-obligation register

This register accounts for every proof placeholder in the saved Phase I snapshot
`/tmp/FBLoverlattice-phase2-start.tar`. Names below are in the `FBLOverLattice`
namespace. The original module determines the grouping; the current module column
tracks declarations moved into supporting modules.

Current module links use the topic folders listed in `FORMALIZATION.md`.
The “Originally” headings retain the module names from the Phase I snapshot.
Moving the modules changed imports only, preserving all proof bodies and
declaration doc-comments.

The snapshot contains **154 proof obligations in 136 declarations**: **115 theorem
proofs** and **39 construction-field proofs in 21 definitions or instances**. The
current source has no remaining placeholders. Of the original obligations,
**152 are proved with their original statements**; **two exact representation
claims were replaced at the user's request, and their corrected statements
are proved**. Thus 134 original declarations are proved unchanged, and the
other two have proved replacements. The removed exact statements are not
claimed as proved.

| Original module | Theorem obligations | Construction-field obligations | Total |
| --- | ---: | ---: | ---: |
| `Basic` | 8 | 2 | 10 |
| `Representation` | 16 | 1 | 17 |
| `FunctionalModel` | 4 | 17 | 21 |
| `Structure` | 26 | 1 | 27 |
| `Operators` | 26 | 11 | 37 |
| `Examples` | 21 | 4 | 25 |
| `Auxiliary` | 14 | 3 | 17 |
| **Total** | **115** | **39** | **154** |

Status meanings:

- **Proved**: the declaration and its dependencies have no proof placeholder or
  custom axiom; the axiom audit reports only `propext`, `Classical.choice`, and/or
  `Quot.sound`.
- **Replaced; proved**: the original exact statement was removed by explicit
  user instruction. Its replacement states either uniform norm equivalence or
  a lattice isomorphism with forward bound one and inverse bound two, and passes
  the same strict axiom audit.

The current audit `lake env lean scripts/AuditProofs.lean` checks all 758
elaborated project declarations, including private and generated declarations,
and passes with no unfinished dependencies or custom axioms. The powerset
restriction isometry continues to use the separately proved finite-retraction
norm formula.

The documentation and BanLat reuse pass preserves all declaration headers.
All 443 explicit declarations, including three local instances omitted by the
earlier inventory, now have explanatory doc-comments. The source audit
`python3 scripts/audit_docstrings.py` and a Lean environment check both confirm
443 documented declarations. Principal-gauge completeness now uses BanLat's
uniform-completeness theorem, with the zero and modulus reductions preserving
the original generality. Other simplifications reuse library inclusions,
composition laws and the existing generator-extensionality theorem. Details
are recorded in `FORMALIZATION.md`; the obligation statuses below are unchanged.

The subsequent paper-reference pass adds numbered source citations to the
corresponding doc-comments and identifies supporting assertions by the proof
they serve. This changes comments only; declaration links below track the
updated source locations.

The earlier Phase II audit compared the 115 original theorem headers after
whitespace normalization. The present revision changes exactly two of those
statements, with the replacements recorded below. No underlying construction
data or norm instance has changed. The endpoint and boundary definitions,
order-density predicates, quasi-interior criterion, separating series, truncation,
and the author's uniform-constant interpretation of the strong Nakano property
are preserved. Construction rows below count each original proof field, including
multiple fields in one declaration. Every original instance containing a
placeholder was named; anonymous instances had no original placeholder and are
not additional obligations.

## Originally `Basic.lean`

| Declaration | Original holes | Current module | Status |
| --- | ---: | --- | --- |
| `relationIdeal_isClosed` | 1 | [Construction.Basic](../FBLOverLattice/Construction/Basic.lean#L77) | Proved |
| `delta`<br>Fields: `map_sup'`, `map_inf'` | 2 | [Construction.Basic](../FBLOverLattice/Construction/Basic.lean#L102) | Proved |
| `norm_delta_le_one` | 1 | [Construction.Basic](../FBLOverLattice/Construction/Basic.lean#L120) | Proved |
| `dense_FVL` | 1 | [Construction.Basic](../FBLOverLattice/Construction/Basic.lean#L149) | Proved |
| `exists_unique_lift` | 1 | [Construction.Basic](../FBLOverLattice/Construction/Basic.lean#L213) | Proved |
| `lift_isVecLatHom` | 1 | [Construction.Basic](../FBLOverLattice/Construction/Basic.lean#L271) | Proved |
| `lift_delta` | 1 | [Construction.Basic](../FBLOverLattice/Construction/Basic.lean#L279) | Proved |
| `norm_lift` | 1 | [Construction.Basic](../FBLOverLattice/Construction/Basic.lean#L288) | Proved |
| `unique_free` | 1 | [Construction.Basic](../FBLOverLattice/Construction/Basic.lean#L504) | Proved |

## Originally `Representation.lean`

| Declaration | Original holes | Current module | Status |
| --- | ---: | --- | --- |
| `dualCompactSpace`<br>Instance: `CompactSpace (Dual L)`<br>Fields: `isCompact_univ` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L33) | Proved |
| `coordinate_homogeneous` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L174) | Proved |
| `coordinate_freeENorm_le_one` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L179) | Proved |
| `repr_delta` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L292) | Proved |
| `repr_isVecLatHom` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L297) | Proved |
| `continuous_repr` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L336) | Proved |
| `repr_homogeneous` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L359) | Proved |
| `repr_freeENorm_ne_top` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L440) | Proved |
| `norm_eq_freeNorm` → `norm_equiv_freeNorm` | 1 | [Representation.NormEquivalence](../FBLOverLattice/Representation/NormEquivalence.lean#L29) | Replaced; proved |
| `abs_repr_le_norm` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L445) | Proved |
| `repr_injective` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L494) | Proved |
| `le_iff_repr_le` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L502) | Proved |
| `delta_injective` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L513) | Proved |
| `FVL_finite_support` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L533) | Proved |
| `countable_support` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L543) | Proved |
| `countable_coordinate_dependence` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L578) | Proved |
| `exists_repr_of_continuous_homogeneous` | 1 | [Representation.Core](../FBLOverLattice/Representation/Core.lean#L628) | Proved |

## Originally `FunctionalModel.lean`

| Declaration | Original holes | Current module | Status |
| --- | ---: | --- | --- |
| `finiteHomogeneousSublattice`<br>Fields: `zero_mem'`, `add_mem'`, `smul_mem'`, `sup_mem'` | 4 | [Representation.FunctionModel](../FBLOverLattice/Representation/FunctionModel.lean#L21) | Proved |
| `functionSpaceNormedAddCommGroup`<br>Instance: `NormedAddCommGroup (FunctionSpace L)`<br>Fields: `norm_nonneg`, `norm_smul`, `norm_triangle`, `norm_eq_zero_iff` | 4 | [Representation.FunctionModel](../FBLOverLattice/Representation/FunctionModel.lean#L59) | Proved |
| `functionSpaceNormedVectorLattice`<br>Instance: `NormedVectorLattice (FunctionSpace L)`<br>Fields: `solid`, `norm_smul` | 2 | [Representation.FunctionModel](../FBLOverLattice/Representation/FunctionModel.lean#L92) | Proved |
| `functionSpaceBanachLattice`<br>Instance: `BanachLattice (FunctionSpace L)`<br>Fields: `complete` (now supplied by `functionSpaceCompleteSpace`) | 1 | [Representation.FunctionModel](../FBLOverLattice/Representation/FunctionModel.lean#L185) | Proved |
| `coordinateVector`<br>Fields: finite-free-norm membership proof | 1 | [Representation.FunctionModel](../FBLOverLattice/Representation/FunctionModel.lean#L189) | Proved |
| `exists_functionModel_isometry` → `exists_functionModel_isomorphism` | 1 | [Representation.FunctionModel](../FBLOverLattice/Representation/FunctionModel.lean#L209) | Replaced; proved |
| `norm_comparison` | 1 | [Representation.FunctionModel](../FBLOverLattice/Representation/FunctionModel.lean#L269) | Proved |
| `continuousHomogeneousSublattice`<br>Fields: `zero_mem'`, `add_mem'`, `smul_mem'`, `sup_mem'` | 4 | [Representation.FunctionModel](../FBLOverLattice/Representation/FunctionModel.lean#L274) | Proved |
| `continuousHomogeneous_isClosed` | 1 | [Representation.FunctionModel](../FBLOverLattice/Representation/FunctionModel.lean#L283) | Proved |
| `amModelAMSpace`<br>Instance: `AMSpace (AMModel L)`<br>Fields: `norm_add_eq_max_of_inf_eq_zero` | 1 | [Representation.FunctionModel](../FBLOverLattice/Representation/FunctionModel.lean#L304) | Proved |
| `exists_AM_representation` | 1 | [Representation.FunctionModel](../FBLOverLattice/Representation/FunctionModel.lean#L312) | Proved |

## Originally `Structure.lean`

| Declaration | Original holes | Current module | Status |
| --- | ---: | --- | --- |
| `boundaryCompactSpace`<br>Instance: `CompactSpace (Boundary a b)`<br>Fields: `isCompact_univ` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L50) | Proved |
| `endpointUnit_strong` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L66) | Proved |
| `boundary_representation` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L77) | Proved |
| `strong_separation` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L89) | Proved |
| `strongUnit_iff_endpoints` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L98) | Proved |
| `strongNakano_iff_endpoints` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L107) | Proved |
| `density_FBL` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L119) | Proved |
| `generators_separated` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L124) | Proved |
| `separable_iff_countable` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L130) | Proved |
| `interval_density_bounds` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L138) | Proved |
| `orderDense_of_dense_constants` | 1 | [Density.DenseSublattice](../FBLOverLattice/Density/DenseSublattice.lean#L42) | Proved |
| `isLUB_of_dense_constants` | 1 | [Density.DenseSublattice](../FBLOverLattice/Density/DenseSublattice.lean#L30) | Proved |
| `orderDense_FVL_of_endpoints` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L150) | Proved |
| `orderDense_FVL_of_countablyOrderBounded` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L164) | Proved |
| `countablyOrderBounded_of_orderDense_FVL` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L175) | Proved |
| `exists_nonconstant_dual_iff` | 1 | [Order.DualPaths](../FBLOverLattice/Order/DualPaths.lean#L32) | Proved |
| `punctured_dual_pathConnected` | 1 | [Order.DualPaths](../FBLOverLattice/Order/DualPaths.lean#L93) | Proved |
| `familyCozero_repr` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L192) | Proved |
| `projectionBand_trivial` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L207) | Proved |
| `not_dedekindSigmaComplete` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L218) | Proved |
| `not_orderContinuousNorm` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L224) | Proved |
| `no_atoms` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L229) | Proved |
| `abs_delta_weakOrderUnit` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L234) | Proved |
| `quasiInteriorPoint_iff` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L260) | Proved |
| `summable_separatingSeries` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L271) | Proved |
| `separatingSeries_quasiInteriorPoint` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L277) | Proved |
| `truncate_tendsto_of_strictlyPositive` | 1 | [Results.Structure](../FBLOverLattice/Results/Structure.lean#L290) | Proved |

## Originally `Operators.lean`

| Declaration | Original holes | Current module | Status |
| --- | ---: | --- | --- |
| `dualMap`<br>Fields: dual lattice laws and bound | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L37) | Proved |
| `induced_isVecLatHom` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L49) | Proved |
| `induced_delta` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L60) | Proved |
| `norm_induced_le_one` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L65) | Proved |
| `induced_repr` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L73) | Proved |
| `induced_comp` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L87) | Proved |
| `induced_id` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L96) | Proved |
| `induced_surjective` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L103) | Proved |
| `injective_of_induced_injective` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L148) | Proved |
| `intervalSublattice`<br>Fields: `supClosed'`, `infClosed'` | 2 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L158) | Proved |
| `intervalNonempty` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L164) | Proved |
| `intervalRetraction`<br>Fields: `toFun` membership, `map_sup'`, `map_inf'` | 3 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L175) | Proved |
| `interval_retract` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L188) | Proved |
| `interval_induced_isometry` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L199) | Proved |
| `induced_surjective_iff_image` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L240) | Proved |
| `imageBoundaryMap`<br>Fields: boundary membership proof | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L269) | Proved |
| `induced_surjective_iff_boundary_injective` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L278) | Proved |
| `phi_lattice` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L335) | Proved |
| `abs_phi_le_norm` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L345) | Proved |
| `phi_homogeneous` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L358) | Proved |
| `repr_eq_comp_phi` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L365) | Proved |
| `continuous_phi` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L378) | Proved |
| `phi_injective_of_denseRange` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L384) | Proved |
| `equiv_operator_norm_le_one` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L399) | Proved |
| `phiOfEquiv_bijective` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L424) | Proved |
| `phiOfEquiv_inverse` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L431) | Proved |
| `phi_finite_sum_bound` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L438) | Proved |
| `oppositeDual`<br>Fields: `toFun` membership, `invFun` membership, `left_inv`, `right_inv` | 4 | [Operators.Opposite](../FBLOverLattice/Operators/Opposite.lean#L11) | Proved |
| `oppositeDual_apply` | 1 | [Operators.Opposite](../FBLOverLattice/Operators/Opposite.lean#L25) | Proved |
| `exists_opposite_isometry` | 1 | [Operators.Opposite](../FBLOverLattice/Operators/Opposite.lean#L77) | Proved |
| `isometry_of_orderIso` | 1 | [Operators.Basic](../FBLOverLattice/Operators/Basic.lean#L464) | Proved |

## Originally `Examples.lean`

| Declaration | Original holes | Current module | Status |
| --- | ---: | --- | --- |
| `restrictTo`<br>Fields: subtype membership proof | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L76) | Proved |
| `restrictTo_lattice` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L86) | Proved |
| `powerset_restriction_isometry` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L114) | Proved |
| `powerset_repr_outside` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L100) | Proved |
| `powerset_coordinate_dichotomy` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L128) | Proved |
| `powerset_singleton_interval_separable` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L153) | Proved |
| `powerset_singleton_interval_density` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L200) | Proved |
| `powerset_interval_cardinality` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L209) | Proved |
| `powerset_infinite_interval_density` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L219) | Proved |
| `adjoinedCharacter`<br>Fields: dual lattice laws and bound | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L237) | Proved |
| `adjoined_endpoints_lt` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L261) | Proved |
| `adjoined_interval_cardinality` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L265) | Proved |
| `adjoinedIntervalElement_mem` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L287) | Proved |
| `adjoinedIntervalElement_values` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L297) | Proved |
| `adjoinedIntervalElement_separated` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L306) | Proved |
| `adjoined_interval_density` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L316) | Proved |
| `diamondChain`<br>Fields: `supClosed'`, `infClosed'` | 2 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L328) | Proved |
| `diamondInclusion_not_surjective` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L349) | Proved |
| `diamond_dualMap_injective` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L381) | Proved |
| `diamond_induced_surjective` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L401) | Proved |
| `diamond_injective_induced_not_injective` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L449) | Proved |
| `fivePoint_cardinality` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L481) | Proved |
| `fivePoint_not_selfDual` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L489) | Proved |
| `fivePoint_free_isometric_opposite` | 1 | [Examples.Paper](../FBLOverLattice/Examples/Paper.lean#L534) | Proved |

## Originally `Auxiliary.lean`

| Declaration | Original holes | Current module | Status |
| --- | ---: | --- | --- |
| `exists_unique_set_lift` | 1 | [Results.Auxiliary](../FBLOverLattice/Results/Auxiliary.lean#L15) | Proved |
| `isFree_delta` | 1 | [Results.Auxiliary](../FBLOverLattice/Results/Auxiliary.lean#L23) | Proved |
| `quotientMap_surjective` | 1 | [Results.Auxiliary](../FBLOverLattice/Results/Auxiliary.lean#L29) | Proved |
| `isometry_to_canonical_image` | 1 | [Results.Auxiliary](../FBLOverLattice/Results/Auxiliary.lean#L35) | Proved |
| `distributive_of_delta_injective` | 1 | [Results.Auxiliary](../FBLOverLattice/Results/Auxiliary.lean#L42) | Proved |
| `paperStrongNakano_iff_strongUnit_AM` | 1 | [Order.Nakano](../FBLOverLattice/Order/Nakano.lean#L40) | Proved |
| `strongUnit_uniform_generator_bound` | 1 | [Results.Auxiliary](../FBLOverLattice/Results/Auxiliary.lean#L51) | Proved |
| `density_FreeSet` | 1 | [Results.Auxiliary](../FBLOverLattice/Results/Auxiliary.lean#L59) | Proved |
| `intervalProjection_idempotent` | 1 | [Results.Auxiliary](../FBLOverLattice/Results/Auxiliary.lean#L70) | Proved |
| `intervalProjection_fixes` | 1 | [Results.Auxiliary](../FBLOverLattice/Results/Auxiliary.lean#L76) | Proved |
| `chainCutDual`<br>Fields: dual lattice laws and bound | 1 | [Density.Chains](../FBLOverLattice/Density/Chains.lean#L14) | Proved |
| `chainDualCombination`<br>Fields: dual lattice laws and bound | 1 | [Density.Chains](../FBLOverLattice/Density/Chains.lean#L27) | Proved |
| `obstruction_series_summable` | 1 | [Density.Chains](../FBLOverLattice/Density/Chains.lean#L53) | Proved |
| `orderDensityObstruction_properties` | 1 | [Density.Chains](../FBLOverLattice/Density/Chains.lean#L87) | Proved |
| `affineToConstant`<br>Fields: dual lattice laws and bound | 1 | [Order.DualPaths](../FBLOverLattice/Order/DualPaths.lean#L11) | Proved |
| `coordinate_zero_empty_interior` | 1 | [Order.DualPaths](../FBLOverLattice/Order/DualPaths.lean#L111) | Proved |
| `quasiInteriorPoint_repr_pos` | 1 | [Results.Auxiliary](../FBLOverLattice/Results/Auxiliary.lean#L82) | Proved |

## Corrected representation dependencies

The finite-lattice exact norm formula, the norm formula for lattices with finite
retractions, and reduction to the distributive canonical image are proved in
`FiniteExactNorm`, `FiniteRetractionNorm`, and `CanonicalNormReduction`, and remain
unchanged. For general lattices, `norm_equiv_freeNorm` combines
`freeNorm_repr_le_norm`, `norm_asContinuousFunction_le_freeNorm`, and
`norm_le_two_norm_asContinuousFunction`. The corrected function-model theorem
uses this estimate to obtain closed range and a bounded inverse. No proof of
the removed general equality or isometry is asserted. The amended formalization
passes the complete build, source-placeholder audit, and strict axiom audit.
