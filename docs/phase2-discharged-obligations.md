# Phase II discharged-obligation register

This register accounts for every proof placeholder in the saved Phase I snapshot
`/tmp/FBLoverlattice-phase2-start.tar`. Names below are in the `FBLOverLattice`
namespace. The original module determines the grouping; the current module column
tracks declarations moved into supporting modules.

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

The current audit `lake env lean scripts/AuditProofs.lean` checks all 761
elaborated project declarations, including private and generated declarations,
and passes with no unfinished dependencies or custom axioms. The powerset
restriction isometry continues to use the separately proved finite-retraction
norm formula.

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
| `relationIdeal_isClosed` | 1 | [Basic](../FBLOverLattice/Basic.lean#L96) | Proved |
| `delta`<br>Fields: `map_sup'`, `map_inf'` | 2 | [Basic](../FBLOverLattice/Basic.lean#L116) | Proved |
| `norm_delta_le_one` | 1 | [Basic](../FBLOverLattice/Basic.lean#L134) | Proved |
| `dense_FVL` | 1 | [Basic](../FBLOverLattice/Basic.lean#L163) | Proved |
| `exists_unique_lift` | 1 | [Basic](../FBLOverLattice/Basic.lean#L224) | Proved |
| `lift_isVecLatHom` | 1 | [Basic](../FBLOverLattice/Basic.lean#L280) | Proved |
| `lift_delta` | 1 | [Basic](../FBLOverLattice/Basic.lean#L287) | Proved |
| `norm_lift` | 1 | [Basic](../FBLOverLattice/Basic.lean#L294) | Proved |
| `unique_free` | 1 | [Basic](../FBLOverLattice/Basic.lean#L518) | Proved |

## Originally `Representation.lean`

| Declaration | Original holes | Current module | Status |
| --- | ---: | --- | --- |
| `dualCompactSpace`<br>Instance: `CompactSpace (Dual L)`<br>Fields: `isCompact_univ` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L31) | Proved |
| `coordinate_homogeneous` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L161) | Proved |
| `coordinate_freeENorm_le_one` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L166) | Proved |
| `repr_delta` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L272) | Proved |
| `repr_isVecLatHom` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L277) | Proved |
| `continuous_repr` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L309) | Proved |
| `repr_homogeneous` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L346) | Proved |
| `repr_freeENorm_ne_top` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L431) | Proved |
| `norm_eq_freeNorm` → `norm_equiv_freeNorm` | 1 | [Representation](../FBLOverLattice/Representation.lean#L31) | Replaced; proved |
| `abs_repr_le_norm` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L436) | Proved |
| `repr_injective` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L481) | Proved |
| `le_iff_repr_le` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L496) | Proved |
| `delta_injective` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L509) | Proved |
| `FVL_finite_support` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L528) | Proved |
| `countable_support` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L550) | Proved |
| `countable_coordinate_dependence` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L590) | Proved |
| `exists_repr_of_continuous_homogeneous` | 1 | [RepresentationCore](../FBLOverLattice/RepresentationCore.lean#L638) | Proved |

## Originally `FunctionalModel.lean`

| Declaration | Original holes | Current module | Status |
| --- | ---: | --- | --- |
| `finiteHomogeneousSublattice`<br>Fields: `zero_mem'`, `add_mem'`, `smul_mem'`, `sup_mem'` | 4 | [FunctionalModel](../FBLOverLattice/FunctionalModel.lean#L20) | Proved |
| `functionSpaceNormedAddCommGroup`<br>Instance: `NormedAddCommGroup (FunctionSpace L)`<br>Fields: `norm_nonneg`, `norm_smul`, `norm_triangle`, `norm_eq_zero_iff` | 4 | [FunctionalModel](../FBLOverLattice/FunctionalModel.lean#L50) | Proved |
| `functionSpaceNormedVectorLattice`<br>Instance: `NormedVectorLattice (FunctionSpace L)`<br>Fields: `solid`, `norm_smul` | 2 | [FunctionalModel](../FBLOverLattice/FunctionalModel.lean#L81) | Proved |
| `functionSpaceBanachLattice`<br>Instance: `BanachLattice (FunctionSpace L)`<br>Fields: `complete` (now supplied by `functionSpaceCompleteSpace`) | 1 | [FunctionalModel](../FBLOverLattice/FunctionalModel.lean#L163) | Proved |
| `coordinateVector`<br>Fields: finite-free-norm membership proof | 1 | [FunctionalModel](../FBLOverLattice/FunctionalModel.lean#L167) | Proved |
| `exists_functionModel_isometry` → `exists_functionModel_isomorphism` | 1 | [FunctionalModel](../FBLOverLattice/FunctionalModel.lean#L184) | Replaced; proved |
| `norm_comparison` | 1 | [FunctionalModel](../FBLOverLattice/FunctionalModel.lean#L256) | Proved |
| `continuousHomogeneousSublattice`<br>Fields: `zero_mem'`, `add_mem'`, `smul_mem'`, `sup_mem'` | 4 | [FunctionalModel](../FBLOverLattice/FunctionalModel.lean#L261) | Proved |
| `continuousHomogeneous_isClosed` | 1 | [FunctionalModel](../FBLOverLattice/FunctionalModel.lean#L270) | Proved |
| `amModelAMSpace`<br>Instance: `AMSpace (AMModel L)`<br>Fields: `norm_add_eq_max_of_inf_eq_zero` | 1 | [FunctionalModel](../FBLOverLattice/FunctionalModel.lean#L286) | Proved |
| `exists_AM_representation` | 1 | [FunctionalModel](../FBLOverLattice/FunctionalModel.lean#L295) | Proved |

## Originally `Structure.lean`

| Declaration | Original holes | Current module | Status |
| --- | ---: | --- | --- |
| `boundaryCompactSpace`<br>Instance: `CompactSpace (Boundary a b)`<br>Fields: `isCompact_univ` | 1 | [Structure](../FBLOverLattice/Structure.lean#L47) | Proved |
| `endpointUnit_strong` | 1 | [Structure](../FBLOverLattice/Structure.lean#L62) | Proved |
| `boundary_representation` | 1 | [Structure](../FBLOverLattice/Structure.lean#L72) | Proved |
| `strong_separation` | 1 | [Structure](../FBLOverLattice/Structure.lean#L83) | Proved |
| `strongUnit_iff_endpoints` | 1 | [Structure](../FBLOverLattice/Structure.lean#L91) | Proved |
| `strongNakano_iff_endpoints` | 1 | [Structure](../FBLOverLattice/Structure.lean#L100) | Proved |
| `density_FBL` | 1 | [Structure](../FBLOverLattice/Structure.lean#L111) | Proved |
| `generators_separated` | 1 | [Structure](../FBLOverLattice/Structure.lean#L116) | Proved |
| `separable_iff_countable` | 1 | [Structure](../FBLOverLattice/Structure.lean#L121) | Proved |
| `interval_density_bounds` | 1 | [Structure](../FBLOverLattice/Structure.lean#L127) | Proved |
| `orderDense_of_dense_constants` | 1 | [DenseSublattice](../FBLOverLattice/DenseSublattice.lean#L38) | Proved |
| `isLUB_of_dense_constants` | 1 | [DenseSublattice](../FBLOverLattice/DenseSublattice.lean#L26) | Proved |
| `orderDense_FVL_of_endpoints` | 1 | [Structure](../FBLOverLattice/Structure.lean#L139) | Proved |
| `orderDense_FVL_of_countablyOrderBounded` | 1 | [Structure](../FBLOverLattice/Structure.lean#L152) | Proved |
| `countablyOrderBounded_of_orderDense_FVL` | 1 | [Structure](../FBLOverLattice/Structure.lean#L162) | Proved |
| `exists_nonconstant_dual_iff` | 1 | [DualPaths](../FBLOverLattice/DualPaths.lean#L32) | Proved |
| `punctured_dual_pathConnected` | 1 | [DualPaths](../FBLOverLattice/DualPaths.lean#L92) | Proved |
| `familyCozero_repr` | 1 | [Structure](../FBLOverLattice/Structure.lean#L178) | Proved |
| `projectionBand_trivial` | 1 | [Structure](../FBLOverLattice/Structure.lean#L192) | Proved |
| `not_dedekindSigmaComplete` | 1 | [Structure](../FBLOverLattice/Structure.lean#L203) | Proved |
| `not_orderContinuousNorm` | 1 | [Structure](../FBLOverLattice/Structure.lean#L208) | Proved |
| `no_atoms` | 1 | [Structure](../FBLOverLattice/Structure.lean#L213) | Proved |
| `abs_delta_weakOrderUnit` | 1 | [Structure](../FBLOverLattice/Structure.lean#L218) | Proved |
| `quasiInteriorPoint_iff` | 1 | [Structure](../FBLOverLattice/Structure.lean#L243) | Proved |
| `summable_separatingSeries` | 1 | [Structure](../FBLOverLattice/Structure.lean#L253) | Proved |
| `separatingSeries_quasiInteriorPoint` | 1 | [Structure](../FBLOverLattice/Structure.lean#L258) | Proved |
| `truncate_tendsto_of_strictlyPositive` | 1 | [Structure](../FBLOverLattice/Structure.lean#L271) | Proved |

## Originally `Operators.lean`

| Declaration | Original holes | Current module | Status |
| --- | ---: | --- | --- |
| `dualMap`<br>Fields: dual lattice laws and bound | 1 | [Operators](../FBLOverLattice/Operators.lean#L52) | Proved |
| `induced_isVecLatHom` | 1 | [Operators](../FBLOverLattice/Operators.lean#L62) | Proved |
| `induced_delta` | 1 | [Operators](../FBLOverLattice/Operators.lean#L71) | Proved |
| `norm_induced_le_one` | 1 | [Operators](../FBLOverLattice/Operators.lean#L75) | Proved |
| `induced_repr` | 1 | [Operators](../FBLOverLattice/Operators.lean#L79) | Proved |
| `induced_comp` | 1 | [Operators](../FBLOverLattice/Operators.lean#L92) | Proved |
| `induced_id` | 1 | [Operators](../FBLOverLattice/Operators.lean#L101) | Proved |
| `induced_surjective` | 1 | [Operators](../FBLOverLattice/Operators.lean#L107) | Proved |
| `injective_of_induced_injective` | 1 | [Operators](../FBLOverLattice/Operators.lean#L151) | Proved |
| `intervalSublattice`<br>Fields: `supClosed'`, `infClosed'` | 2 | [Operators](../FBLOverLattice/Operators.lean#L161) | Proved |
| `intervalNonempty` | 1 | [Operators](../FBLOverLattice/Operators.lean#L167) | Proved |
| `intervalRetraction`<br>Fields: `toFun` membership, `map_sup'`, `map_inf'` | 3 | [Operators](../FBLOverLattice/Operators.lean#L178) | Proved |
| `interval_retract` | 1 | [Operators](../FBLOverLattice/Operators.lean#L191) | Proved |
| `interval_induced_isometry` | 1 | [Operators](../FBLOverLattice/Operators.lean#L201) | Proved |
| `induced_surjective_iff_image` | 1 | [Operators](../FBLOverLattice/Operators.lean#L240) | Proved |
| `imageBoundaryMap`<br>Fields: boundary membership proof | 1 | [Operators](../FBLOverLattice/Operators.lean#L268) | Proved |
| `induced_surjective_iff_boundary_injective` | 1 | [Operators](../FBLOverLattice/Operators.lean#L275) | Proved |
| `phi_lattice` | 1 | [Operators](../FBLOverLattice/Operators.lean#L332) | Proved |
| `abs_phi_le_norm` | 1 | [Operators](../FBLOverLattice/Operators.lean#L342) | Proved |
| `phi_homogeneous` | 1 | [Operators](../FBLOverLattice/Operators.lean#L355) | Proved |
| `repr_eq_comp_phi` | 1 | [Operators](../FBLOverLattice/Operators.lean#L361) | Proved |
| `continuous_phi` | 1 | [Operators](../FBLOverLattice/Operators.lean#L373) | Proved |
| `phi_injective_of_denseRange` | 1 | [Operators](../FBLOverLattice/Operators.lean#L377) | Proved |
| `equiv_operator_norm_le_one` | 1 | [Operators](../FBLOverLattice/Operators.lean#L391) | Proved |
| `phiOfEquiv_bijective` | 1 | [Operators](../FBLOverLattice/Operators.lean#L413) | Proved |
| `phiOfEquiv_inverse` | 1 | [Operators](../FBLOverLattice/Operators.lean#L419) | Proved |
| `phi_finite_sum_bound` | 1 | [Operators](../FBLOverLattice/Operators.lean#L425) | Proved |
| `oppositeDual`<br>Fields: `toFun` membership, `invFun` membership, `left_inv`, `right_inv` | 4 | [Opposite](../FBLOverLattice/Opposite.lean#L10) | Proved |
| `oppositeDual_apply` | 1 | [Opposite](../FBLOverLattice/Opposite.lean#L23) | Proved |
| `exists_opposite_isometry` | 1 | [Opposite](../FBLOverLattice/Opposite.lean#L75) | Proved |
| `isometry_of_orderIso` | 1 | [Operators](../FBLOverLattice/Operators.lean#L450) | Proved |

## Originally `Examples.lean`

| Declaration | Original holes | Current module | Status |
| --- | ---: | --- | --- |
| `restrictTo`<br>Fields: subtype membership proof | 1 | [Examples](../FBLOverLattice/Examples.lean#L70) | Proved |
| `restrictTo_lattice` | 1 | [Examples](../FBLOverLattice/Examples.lean#L79) | Proved |
| `powerset_restriction_isometry` | 1 | [Examples](../FBLOverLattice/Examples.lean#L104) | Proved |
| `powerset_repr_outside` | 1 | [Examples](../FBLOverLattice/Examples.lean#L92) | Proved |
| `powerset_coordinate_dichotomy` | 1 | [Examples](../FBLOverLattice/Examples.lean#L117) | Proved |
| `powerset_singleton_interval_separable` | 1 | [Examples](../FBLOverLattice/Examples.lean#L141) | Proved |
| `powerset_singleton_interval_density` | 1 | [Examples](../FBLOverLattice/Examples.lean#L187) | Proved |
| `powerset_interval_cardinality` | 1 | [Examples](../FBLOverLattice/Examples.lean#L196) | Proved |
| `powerset_infinite_interval_density` | 1 | [Examples](../FBLOverLattice/Examples.lean#L205) | Proved |
| `adjoinedCharacter`<br>Fields: dual lattice laws and bound | 1 | [Examples](../FBLOverLattice/Examples.lean#L222) | Proved |
| `adjoined_endpoints_lt` | 1 | [Examples](../FBLOverLattice/Examples.lean#L243) | Proved |
| `adjoined_interval_cardinality` | 1 | [Examples](../FBLOverLattice/Examples.lean#L247) | Proved |
| `adjoinedIntervalElement_mem` | 1 | [Examples](../FBLOverLattice/Examples.lean#L267) | Proved |
| `adjoinedIntervalElement_values` | 1 | [Examples](../FBLOverLattice/Examples.lean#L272) | Proved |
| `adjoinedIntervalElement_separated` | 1 | [Examples](../FBLOverLattice/Examples.lean#L279) | Proved |
| `adjoined_interval_density` | 1 | [Examples](../FBLOverLattice/Examples.lean#L288) | Proved |
| `diamondChain`<br>Fields: `supClosed'`, `infClosed'` | 2 | [Examples](../FBLOverLattice/Examples.lean#L300) | Proved |
| `diamondInclusion_not_surjective` | 1 | [Examples](../FBLOverLattice/Examples.lean#L318) | Proved |
| `diamond_dualMap_injective` | 1 | [Examples](../FBLOverLattice/Examples.lean#L345) | Proved |
| `diamond_induced_surjective` | 1 | [Examples](../FBLOverLattice/Examples.lean#L364) | Proved |
| `diamond_injective_induced_not_injective` | 1 | [Examples](../FBLOverLattice/Examples.lean#L406) | Proved |
| `fivePoint_cardinality` | 1 | [Examples](../FBLOverLattice/Examples.lean#L438) | Proved |
| `fivePoint_not_selfDual` | 1 | [Examples](../FBLOverLattice/Examples.lean#L446) | Proved |
| `fivePoint_free_isometric_opposite` | 1 | [Examples](../FBLOverLattice/Examples.lean#L490) | Proved |

## Originally `Auxiliary.lean`

| Declaration | Original holes | Current module | Status |
| --- | ---: | --- | --- |
| `exists_unique_set_lift` | 1 | [Auxiliary](../FBLOverLattice/Auxiliary.lean#L15) | Proved |
| `isFree_delta` | 1 | [Auxiliary](../FBLOverLattice/Auxiliary.lean#L23) | Proved |
| `quotientMap_surjective` | 1 | [Auxiliary](../FBLOverLattice/Auxiliary.lean#L28) | Proved |
| `isometry_to_canonical_image` | 1 | [Auxiliary](../FBLOverLattice/Auxiliary.lean#L33) | Proved |
| `distributive_of_delta_injective` | 1 | [Auxiliary](../FBLOverLattice/Auxiliary.lean#L39) | Proved |
| `paperStrongNakano_iff_strongUnit_AM` | 1 | [Nakano](../FBLOverLattice/Nakano.lean#L42) | Proved |
| `strongUnit_uniform_generator_bound` | 1 | [Auxiliary](../FBLOverLattice/Auxiliary.lean#L48) | Proved |
| `density_FreeSet` | 1 | [Auxiliary](../FBLOverLattice/Auxiliary.lean#L56) | Proved |
| `intervalProjection_idempotent` | 1 | [Auxiliary](../FBLOverLattice/Auxiliary.lean#L67) | Proved |
| `intervalProjection_fixes` | 1 | [Auxiliary](../FBLOverLattice/Auxiliary.lean#L73) | Proved |
| `chainCutDual`<br>Fields: dual lattice laws and bound | 1 | [ChainOrderDensity](../FBLOverLattice/ChainOrderDensity.lean#L14) | Proved |
| `chainDualCombination`<br>Fields: dual lattice laws and bound | 1 | [ChainOrderDensity](../FBLOverLattice/ChainOrderDensity.lean#L27) | Proved |
| `obstruction_series_summable` | 1 | [ChainOrderDensity](../FBLOverLattice/ChainOrderDensity.lean#L52) | Proved |
| `orderDensityObstruction_properties` | 1 | [ChainOrderDensity](../FBLOverLattice/ChainOrderDensity.lean#L83) | Proved |
| `affineToConstant`<br>Fields: dual lattice laws and bound | 1 | [DualPaths](../FBLOverLattice/DualPaths.lean#L11) | Proved |
| `coordinate_zero_empty_interior` | 1 | [DualPaths](../FBLOverLattice/DualPaths.lean#L110) | Proved |
| `quasiInteriorPoint_repr_pos` | 1 | [Auxiliary](../FBLOverLattice/Auxiliary.lean#L79) | Proved |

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
