import FBLOverLattice.Operators.Basic
import FBLOverLattice.Norms.FiniteRetractions
import FBLOverLattice.Lattice.PowersetRetractions

/-! # The examples and counterexamples in Sections 4, 7 and 8 -/

noncomputable section
open scoped BigOperators ENNReal
open TopologicalSpace

universe u
namespace FBLOverLattice

/-- Given an element `γ` of a type `Γ`, let `L` denote the powerset of `Γ`, and define the open
set `{φ : Dual L | φ (∅) < φ ({γ})}`. -/
def powersetOpen {Γ : Type u} (γ : Γ) : Set (Dual (Set Γ)) :=
  {φ | φ.val ∅ < φ.val {γ}}

/-- The free norm formula of suprema over admissible families for functions on an arbitrary subset
of `Dual L`. -/
def restrictedENorm {L : Type u} [Lattice L] (U : Set (Dual L))
    (f : U → ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (φ : Fin n → U) (_ : Admissible (fun i => (φ i).val)),
    ∑ i, ENNReal.ofReal |f (φ i)|

/-- For `f : Dual L → ℝ`, testing only characters in `U` can only decrease the
admissible-family free seminorm. -/
theorem restrictedENorm_le {L : Type u} [Lattice L] (U : Set (Dual L)) (f : Dual L → ℝ) :
    restrictedENorm U (fun φ => f φ.val) ≤ freeENorm f := by
  refine iSup_le fun n => iSup_le fun φ => iSup_le fun hφ => ?_
  exact le_iSup_of_le n (le_iSup_of_le (fun i => (φ i).val) (le_iSup_of_le hφ le_rfl))

/-- For `f : Dual L → ℝ`, and `U` a subset of `Dual L`, such that `∀ φ ∉ U, f φ = 0`, the
restriction of the free admissible-family seminorm to `U` is equal to the free seminorm. -/
theorem restrictedENorm_eq_of_zero {L : Type u} [Lattice L]
    (U : Set (Dual L)) (f : Dual L → ℝ) (hzero : ∀ φ ∉ U, f φ = 0) :
    restrictedENorm U (fun φ => f φ.val) = freeENorm f := by
  classical
  apply le_antisymm (restrictedENorm_le U f)
  refine iSup_le fun n => iSup_le fun φ => iSup_le fun hφ => ?_
  let P : Fin n → Prop := fun i => φ i ∈ U
  let S := {i : Fin n // P i}
  let e := (Fintype.equivFin S).symm
  let ψ : Fin (Fintype.card S) → U := fun j => ⟨φ (e j).val, (e j).property⟩
  have hψ : Admissible (fun j => (ψ j).val) := by
    intro x
    change (∑ j, |(φ (e j).val).val x|) ≤ 1
    rw [e.sum_comp (fun i : S => |(φ i.val).val x|)]
    apply le_trans _ (hφ x)
    rw [← Fintype.sum_subtype_add_sum_subtype P (fun i => |(φ i).val x|)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hsum : (∑ i, ENNReal.ofReal |f (φ i)|) =
      ∑ j, ENNReal.ofReal |f (ψ j).val| := by
    change (∑ i, ENNReal.ofReal |f (φ i)|) = ∑ j, ENNReal.ofReal |f (φ (e j).val)|
    rw [e.sum_comp (fun i : S => ENNReal.ofReal |f (φ i.val)|),
      ← Fintype.sum_subtype_add_sum_subtype P (fun i => ENNReal.ofReal |f (φ i)|)]
    have hz : (∑ i : {i : Fin n // ¬ P i}, ENNReal.ofReal |f (φ i.val)|) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hzero (φ i.val) i.property]
      simp
    rw [hz, add_zero]
  rw [hsum]
  exact le_iSup_of_le (Fintype.card S) (le_iSup_of_le ψ (le_iSup_of_le hψ le_rfl))

/-- The continuous functions on `U`, a subset of `Dual L`, with finite restricted free norm. -/
def RestrictedContinuous {L : Type u} [Lattice L] (U : Set (Dual L)) :=
  {f : C(U, ℝ) // restrictedENorm U f ≠ ⊤}

/-- Equip continuous functions on `U` with the real-valued restricted admissible-family
norm. -/
instance {L : Type u} [Lattice L] (U : Set (Dual L)) : Norm (RestrictedContinuous U) :=
  ⟨fun f => (restrictedENorm U f.val).toReal⟩

/-- Restriction of `f : FBL L` to a continuous function on `U`. -/
def restrictTo {L : Type u} [Lattice L] [Nonempty L]
    (U : Set (Dual L)) (f : FBL L) : RestrictedContinuous U :=
  ⟨(asContinuousFunction f).comp ⟨Subtype.val, continuous_subtype_val⟩, by
    apply ne_top_of_le_ne_top (repr_freeENorm_ne_top f)
    refine iSup_le fun n => iSup_le fun φ => iSup_le fun hφ => ?_
    exact le_iSup_of_le n (le_iSup_of_le (fun i => (φ i).val)
      (le_iSup_of_le hφ le_rfl))⟩

/-- Restriction of elements of `FBL L` to continuous function on `U` preserves the pointwise
lattice operations. -/
theorem restrictTo_lattice {L : Type u} [Lattice L] [Nonempty L]
    (U : Set (Dual L)) (f g : FBL L) :
    (restrictTo U (f ⊔ g)).val = (restrictTo U f).val ⊔ (restrictTo U g).val ∧
    (restrictTo U (f ⊓ g)).val = (restrictTo U f).val ⊓ (restrictTo U g).val := by
  constructor
  · apply ContinuousMap.ext
    intro φ
    exact (repr_isVecLatHom φ.val).map_sup' f g
  · apply ContinuousMap.ext
    intro φ
    exact (repr_isVecLatHom φ.val).map_inf' f g

/-- Outside the open set `{φ : Dual (Set Γ) | φ (∅) < φ ({γ})}`, all elements of `FBL (Set Γ)`
lying in the interval `[delta ∅, delta {γ}]` agree at the endpoints. -/
theorem powerset_repr_outside {Γ : Type u} (γ : Γ) (f : FBL (Set Γ))
    (hf : f ∈ Set.Icc (delta ∅) (delta {γ}))
    (φ : Dual (Set Γ)) (hφ : φ ∉ powersetOpen γ) :
    repr f φ = φ.val ∅ ∧ φ.val ∅ = φ.val {γ} := by
  have heq : φ.val ∅ = φ.val {γ} := le_antisymm
    (OrderHomClass.monotone (dualHom φ) (Set.empty_subset _)) (le_of_not_gt hφ)
  have hlow := (le_iff_repr_le _ _).mp hf.1 φ
  have hhigh := (le_iff_repr_le _ _).mp hf.2 φ
  simp only [repr_delta] at hlow hhigh
  exact ⟨le_antisymm (hhigh.trans_eq heq.symm) hlow, heq⟩

/-- The restriction of elements of `FBL (Set Γ)` to continuous functions on the open set
`{φ : Dual (Set Γ) | φ (∅) < φ ({γ})}` is an isometry on the interval `[delta ∅, delta {γ}]`
(pairwise distances). -/
theorem powerset_restriction_isometry {Γ : Type u} (γ : Γ)
    (f g : FBL (Set Γ)) (hf : f ∈ Set.Icc (delta ∅) (delta {γ}))
    (hg : g ∈ Set.Icc (delta ∅) (delta {γ})) :
    ‖f - g‖ = ‖restrictTo (powersetOpen γ) (f - g)‖ := by
  rw [norm_eq_freeNorm_of_finite_retractions powerset_finite_retractions]
  change (freeENorm (repr (f - g))).toReal =
    (restrictedENorm (powersetOpen γ) (fun φ => repr (f - g) φ.val)).toReal
  rw [restrictedENorm_eq_of_zero]
  intro φ hφ
  rw [repr_sub, (powerset_repr_outside γ f hf φ hφ).1,
    (powerset_repr_outside γ g hg φ hφ).1, sub_self]

/-- If `A : Set Γ` and `φ` belongs to the open set `{φ : Dual (Set Γ) | φ (∅) < φ ({γ})}` we have
for all `A`, either `φ.val A = φ.val ∅` (if `γ ∉ A`) or `φ.val A = φ.val {γ}` (if `γ ∈ A`). -/
theorem powerset_coordinate_dichotomy {Γ : Type u} (γ : Γ) (A : Set Γ)
    (φ : Dual (Set Γ)) (hφ : φ ∈ powersetOpen γ) :
    (γ ∉ A → φ.val A = φ.val ∅) ∧ (γ ∈ A → φ.val A = φ.val {γ}) := by
  have hout (B : Set Γ) (hB : γ ∉ B) : φ.val B = φ.val ∅ := by
    have hmeet : B ∩ {γ} = ∅ := by ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]; intro hx h; subst x; exact hB hx
    have hh := φ.property.2.1 B {γ}
    change φ.val (B ∩ {γ}) = min (φ.val B) (φ.val {γ}) at hh
    rw [hmeet] at hh
    by_cases hle : φ.val B ≤ φ.val {γ}
    · exact (hh.trans (min_eq_left hle)).symm
    · have hbad := hh.trans (min_eq_right (le_of_not_ge hle))
      exact False.elim ((ne_of_lt hφ) hbad)
  have htop : φ.val Set.univ = φ.val {γ} := by
    have hh := φ.property.1 {γ} ({γ}ᶜ)
    change φ.val ({γ} ∪ {γ}ᶜ) = max (φ.val {γ}) (φ.val {γ}ᶜ) at hh
    rw [Set.union_compl_self, hout ({γ}ᶜ) (by simp)] at hh
    exact hh.trans (max_eq_left (le_of_lt hφ))
  refine ⟨hout A, fun hA => ?_⟩
  apply le_antisymm
  · exact (OrderHomClass.monotone (dualHom φ) (Set.subset_univ A)).trans_eq htop
  · exact OrderHomClass.monotone (dualHom φ) (Set.singleton_subset_iff.mpr hA)

/-- The order interval in `FBL (Set Γ)` given by `[delta (∅ : Set Γ), delta {γ}]` is separable,
regardless of the cardinality of the underlying set. -/
theorem powerset_singleton_interval_separable {Γ : Type u} (γ : Γ) :
    SeparableSpace (Set.Icc (delta (∅ : Set Γ)) (delta {γ})) := by
  classical
  let I := intervalSublattice (∅ : Set Γ) {γ}
  let : Nonempty I := intervalNonempty _ _ (Set.empty_subset _)
  have : Finite I := ((Set.finite_singleton γ).finite_subsets.subset
    (fun _ hx => hx.2)).to_subtype
  have : SeparableSpace (FBL I) := (separable_iff_countable I).mpr inferInstance
  let i := intervalInclusion (∅ : Set Γ) {γ}
  let r := intervalRetraction (∅ : Set Γ) {γ} (Set.empty_subset _)
  have hδ : delta (∅ : Set Γ) ≤ delta {γ} :=
    OrderHomClass.monotone delta (Set.empty_subset _)
  let F : FBL I → Set.Icc (delta (∅ : Set Γ)) (delta {γ}) := fun z =>
    ⟨(induced i z ⊔ delta ∅) ⊓ delta {γ},
      le_inf le_sup_right hδ, inf_le_right⟩
  have hFc : Continuous F :=
    ((induced i).continuous.sup continuous_const |>.inf continuous_const).subtype_mk _
  have hFs : Function.Surjective F := by
    intro f
    refine ⟨induced r f.val, ?_⟩
    apply Subtype.ext
    apply repr_injective
    funext φ
    change repr ((induced i (induced r f.val) ⊔ delta ∅) ⊓ delta {γ}) φ = repr f.val φ
    simp only [repr_inf, repr_sup, repr_delta]
    by_cases hφ : φ ∈ powersetOpen γ
    · have hdual : dualMap r (dualMap i φ) = φ := by
        apply Subtype.ext
        funext A
        change φ.val (∅ ∪ (A ∩ {γ})) = φ.val A
        rw [Set.empty_union]
        by_cases hA : γ ∈ A
        · rw [Set.inter_singleton_of_mem hA]
          exact ((powerset_coordinate_dichotomy γ A φ hφ).2 hA).symm
        · rw [Set.inter_singleton_of_notMem hA]
          exact ((powerset_coordinate_dichotomy γ A φ hφ).1 hA).symm
      rw [induced_repr, induced_repr, hdual]
      have hlo := (le_iff_repr_le _ _).mp f.property.1 φ
      have hhi := (le_iff_repr_le _ _).mp f.property.2 φ
      simp only [repr_delta] at hlo hhi
      rw [max_eq_left hlo, min_eq_left hhi]
    · obtain ⟨hf, he⟩ := powerset_repr_outside γ f.val f.property φ hφ
      rw [← he, min_eq_right (le_max_right _ _), hf]
  exact hFs.denseRange.separableSpace hFc

/-- The order interval in `FBL (Set Γ)` given by `[delta (∅ : Set Γ), delta {γ}]` has density
character exactly aleph-zero. -/
theorem powerset_singleton_interval_density {Γ : Type u} (γ : Γ) :
    densityCharacter (Set.Icc (delta (∅ : Set Γ)) (delta {γ})) =
      Cardinal.aleph0 := by
  have := powerset_singleton_interval_separable γ
  apply le_antisymm (densityCharacter_le_aleph0 _)
  exact (le_max_left _ _).trans (interval_density_bounds (∅ : Set Γ) {γ}
    (by exact Set.empty_ssubset.mpr (Set.singleton_nonempty γ))).1

/-- The order interval in `Set Γ` given by `[∅ , A]` has size `2 ^ |A|`. -/
theorem powerset_interval_cardinality {Γ : Type u} (A : Set Γ) :
    Cardinal.mk (Set.Icc (∅ : Set Γ) A) = 2 ^ Cardinal.mk A := by
  have h : Set.Icc (∅ : Set Γ) A = Set.powerset A := by
    ext B
    simp only [Set.mem_Icc, Set.empty_subset, true_and, Set.mem_powerset_iff]
  rw [h]
  exact Cardinal.mk_powerset A

/-- The order interval in `FBL (Set Γ)` given by `[delta (∅ : Set Γ), delta A]` has uncountable
density character. -/
theorem powerset_infinite_interval_density {Γ : Type u} (A : Set Γ) (hA : A.Infinite) :
    2 ^ Cardinal.mk A ≤ densityCharacter (Set.Icc (delta (∅ : Set Γ)) (delta A)) ∧
      Cardinal.aleph0 < 2 ^ Cardinal.mk A := by
  have : Infinite A := hA.to_subtype
  constructor
  · have h := (interval_density_bounds (∅ : Set Γ) A (Set.empty_ssubset.mpr hA.nonempty)).1
    rw [powerset_interval_cardinality] at h
    exact (le_max_right _ _).trans h
  · exact (Cardinal.aleph0_le_mk A).trans_lt (Cardinal.cantor _)

/-- Attach a new bottom to the powerset lattice `Set Γ`. -/
abbrev AdjoinedPowerset (Γ : Type u) := WithBot (Set Γ)

/-- The empty set as an element of the adjoined powerset with a new bottom. -/
def oldBottom (Γ : Type u) : AdjoinedPowerset Γ := (∅ : Set Γ)

/-- Given `γ : Γ`, the scalar homomorphism on the adjoined powerset with values `-1` at the new
bottom, `1` when `γ ∈ A`, and `0` elsewhere. -/
def adjoinedCharacter {Γ : Type u} (γ : Γ) : Dual (AdjoinedPowerset Γ) := by
  classical
  exact ⟨fun x => match x with
    | none => -1
    | some A => if γ ∈ A then 1 else 0, by
      refine ⟨?_, ?_, ?_⟩
      · intro x y
        cases x <;> cases y <;> simp [WithBot.none_eq_bot, WithBot.some_eq_coe,
          ← WithBot.coe_sup] <;> split_ifs <;> simp_all
      · intro x y
        cases x <;> cases y <;> simp [WithBot.none_eq_bot, WithBot.some_eq_coe,
          ← WithBot.coe_inf] <;> split_ifs <;> simp_all
      · intro x
        cases x <;> simp
        split_ifs <;> norm_num⟩

/-- The separated family
`((\delta_{\hat 0}+\delta_{\{\gamma\}}) \vee\delta_{\hat 0})\wedge\delta_{\emptyset}`
inside `FBL (AdjoinedPowerset Γ)`. -/
def adjoinedIntervalElement {Γ : Type u} (γ : Γ) : FBL (AdjoinedPowerset Γ) :=
  ((delta (⊥ : AdjoinedPowerset Γ) + delta (↑({γ} : Set Γ) : AdjoinedPowerset Γ)) ⊔
    delta (⊥ : AdjoinedPowerset Γ)) ⊓ delta (oldBottom Γ)

/-- The new bottom in the adjoined powerset is strictly smaller than the empty set. -/
theorem adjoined_endpoints_lt (Γ : Type u) : (⊥ : AdjoinedPowerset Γ) < oldBottom Γ :=
  WithBot.bot_lt_coe _

/-- The interval `[⊥, emptyset]` in `AdjoinedPowerset Γ` has precisely two elements. -/
theorem adjoined_interval_cardinality (Γ : Type u) :
    Cardinal.mk (Set.Icc (⊥ : AdjoinedPowerset Γ) (oldBottom Γ)) = 2 := by
  have h : Set.Icc (⊥ : AdjoinedPowerset Γ) (oldBottom Γ) = {⊥, oldBottom Γ} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      cases x with
      | none => exact Or.inl rfl
      | some A =>
        right
        have hA : A ⊆ (∅ : Set Γ) := WithBot.coe_le_coe.mp hx.2
        exact congrArg WithBot.some (Set.subset_empty_iff.mp hA)
    · rintro (rfl | rfl)
      · exact ⟨le_rfl, bot_le⟩
      · exact ⟨bot_le, le_rfl⟩
  rw [h, Cardinal.mk_insert (by simp [oldBottom])]
  norm_num

/-- The functions
`((\delta_{\hat 0}+\delta_{\{\gamma\}}) \vee\delta_{\hat 0})\wedge\delta_{\emptyset}`
 lie in the interval `[delta ⊥, delta (oldBottom Γ)]` in `FBL (AdjoinedPowerset Γ)`. -/
theorem adjoinedIntervalElement_mem {Γ : Type u} (γ : Γ) :
    adjoinedIntervalElement γ ∈ Set.Icc (delta ⊥) (delta (oldBottom Γ)) :=
  ⟨le_inf le_sup_right (OrderHomClass.monotone delta bot_le), inf_le_right⟩

/-- The lattice homomorphism `adjoinedCharacter γ` takes value zero on
`((\delta_{\hat 0}+\delta_{\{\gamma\}}) \vee\delta_{\hat 0})\wedge\delta_{\emptyset}`
and value `-1` on
`((\delta_{\hat 0}+\delta_{\{\eta\}}) \vee\delta_{\hat 0})\wedge\delta_{\emptyset}`
for `γ ≠ η`.
 -/
theorem adjoinedIntervalElement_values {Γ : Type u} (γ η : Γ) (h : γ ≠ η) :
    repr (adjoinedIntervalElement γ) (adjoinedCharacter γ) = 0 ∧
      repr (adjoinedIntervalElement η) (adjoinedCharacter γ) = -1 := by
  simp only [adjoinedIntervalElement, repr_inf, repr_sup, repr_add, repr_delta]
  simp [adjoinedCharacter, oldBottom, h]

/-- The family
`((\delta_{\hat 0}+\delta_{\{\gamma\}}) \vee\delta_{\hat 0})\wedge\delta_{\emptyset}`
is one-separated in the norm of `FBL(AdjoinedPowerset Γ)`. -/
theorem adjoinedIntervalElement_separated {Γ : Type u} (γ η : Γ) (h : γ ≠ η) :
    1 ≤ ‖adjoinedIntervalElement γ - adjoinedIntervalElement η‖ := by
  have hbound := abs_repr_le_norm (adjoinedIntervalElement γ - adjoinedIntervalElement η)
    (adjoinedCharacter γ)
  rw [repr_sub, (adjoinedIntervalElement_values γ η h).1,
    (adjoinedIntervalElement_values γ η h).2] at hbound
  simpa using hbound

/-- The interval `[delta ⊥, delta (oldBottom Γ)]` in `FBL(AdjoinedPowerset Γ)` has density at
least `|Γ|`. -/
theorem adjoined_interval_density (Γ : Type u) [Infinite Γ] :
    Cardinal.mk Γ ≤
      densityCharacter (Set.Icc (delta (⊥ : AdjoinedPowerset Γ)) (delta (oldBottom Γ))) := by
  apply mk_le_densityCharacter_of_pairwise_le_dist
    (fun γ : Γ => ⟨adjoinedIntervalElement γ, adjoinedIntervalElement_mem γ⟩) zero_lt_one
  intro γ η h
  simpa only [Subtype.dist_eq, dist_eq_norm] using adjoinedIntervalElement_separated γ η h

/-- The four-point diamond lattice. -/
abbrev Diamond := Set Bool

/-- The three-point chain `∅ < {false} < {true, false}`. -/
def diamondChain : Sublattice Diamond where
  carrier := {A | A = ∅ ∨ A = {false} ∨ A = Set.univ}
  supClosed' := by
    intro x hx y hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp
  infClosed' := by
    intro x hx y hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp

/-- The three-point chain `∅ < {false} < {true, false}` inside the diamond is non-empty. -/
instance : Nonempty diamondChain := ⟨⟨∅, Or.inl rfl⟩⟩

/-- The inclusion of the three-point chain `∅ < {false} < {true, false}` into the diamond
lattice as a lattice homomorphism. -/
def diamondInclusion : LatticeHom diamondChain Diamond where
  toFun := Subtype.val
  map_sup' := by intros; rfl
  map_inf' := by intros; rfl

/-- The inclusion of the three-point chain `∅ < {false} < {true, false}` into the diamond
lattice is not onto. -/
theorem diamondInclusion_not_surjective : ¬ Function.Surjective diamondInclusion := by
  intro h
  obtain ⟨⟨A, hA⟩, hAeq⟩ := h {true}
  change A = {true} at hAeq
  rcases hA with rfl | rfl | rfl <;>
    simp [Set.ext_iff, Bool.forall_bool] at hAeq

/-- The elements of the  Boolean diamond are: the empty set, the singleton `{false}`, the singleton
`{true}`, and the whole set. -/
theorem diamond_cases (A : Diamond) : A = ∅ ∨ A = {false} ∨ A = {true} ∨ A = Set.univ := by
  by_cases hf : false ∈ A <;> by_cases ht : true ∈ A
  · right; right; right; ext x; cases x <;> simp [hf, ht]
  · right; left; ext x; cases x <;> simp [hf, ht]
  · right; right; left; ext x; cases x <;> simp [hf, ht]
  · left; ext x; cases x <;> simp [hf, ht]

/-- A scalar lattice homomorphism on the diamond sends the two
middle elements to values whose sum equals the sum of its endpoint values. -/
theorem diamond_dual_sum (φ : Dual Diamond) :
    φ.val {false} + φ.val {true} = φ.val ∅ + φ.val Set.univ := by
  have hm := φ.property.2.1 {false} {true}
  have hj := φ.property.1 {false} {true}
  have hmeet : ({false} : Set Bool) ∩ {true} = ∅ := by ext x; cases x <;> simp
  have hjoin : ({false} : Set Bool) ∪ {true} = Set.univ := by ext x; cases x <;> simp
  change φ.val ({false} ∩ {true}) = min (φ.val {false}) (φ.val {true}) at hm
  change φ.val ({false} ∪ {true}) = max (φ.val {false}) (φ.val {true}) at hj
  rw [hmeet] at hm
  rw [hjoin] at hj
  rw [hm, hj, min_add_max]

/-- The pullback of the inclusion of the three-point chain `∅ < {false} < {true, false}` into the
diamond lattice is injective, as every homomorphism is determined by its values on the chain. -/
theorem diamond_dualMap_injective : Function.Injective (dualMap diamondInclusion) := by
  intro φ ψ h
  have hv (A : diamondChain) : φ.val A.val = ψ.val A.val :=
    congrArg (fun ξ : Dual diamondChain => ξ.val A) h
  have hzero := hv ⟨∅, Or.inl rfl⟩
  have hfalse := hv ⟨{false}, Or.inr (Or.inl rfl)⟩
  have hone := hv ⟨Set.univ, Or.inr (Or.inr rfl)⟩
  apply Subtype.ext
  funext A
  rcases diamond_cases A with rfl | rfl | rfl | rfl
  · exact hzero
  · exact hfalse
  · have hφ := diamond_dual_sum φ
    have hψ := diamond_dual_sum ψ
    dsimp at hzero hfalse hone
    linarith
  · exact hone

/-- The Banach lattice homomorphism between free Banach lattices induced by the inclusion of the
three-point chain `∅ < {false} < {true, false}` into the diamond lattice is onto. -/
theorem diamond_induced_surjective : Function.Surjective (induced diamondInclusion) := by
  let a : imageSublattice diamondInclusion := ⟨∅, ⟨∅, Or.inl rfl⟩, rfl⟩
  let b : imageSublattice diamondInclusion := ⟨Set.univ, ⟨Set.univ, Or.inr (Or.inr rfl)⟩, rfl⟩
  apply (induced_surjective_iff_boundary_injective diamondInclusion a b
    (fun _ => Set.empty_subset _) (fun _ => Set.subset_univ _)).mpr
  intro φ ψ h
  apply Subtype.ext
  apply diamond_dualMap_injective
  apply Subtype.ext
  funext A
  exact congrArg (fun ξ : Boundary a b => ξ.val.val ⟨A.val, A, rfl⟩) h

/-- The lattice homomorphism on the three-element
diamond chain taking values `-1`, `0`, and `1` that witnesses the obstruction to extending
homomorphisms to the diamond. -/
def diamondMidpointDual : Dual diamondChain := by
  classical
  refine ⟨fun A => if A.val = ∅ then -1 else if A.val = {false} then 0 else 1, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    change (if x ∪ y = ∅ then (-1 : ℝ) else if x ∪ y = {false} then 0 else 1) = _
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      norm_num [Set.ext_iff, Bool.forall_bool]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    change (if x ∩ y = ∅ then (-1 : ℝ) else if x ∩ y = {false} then 0 else 1) = _
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      norm_num [Set.ext_iff, Bool.forall_bool]
  · rintro ⟨x, hx⟩
    rcases hx with rfl | rfl | rfl <;> norm_num [Set.ext_iff, Bool.forall_bool]

/-- A real lattice homomorphism on the diamond sends each middle element to one of the endpoint
values. -/
theorem diamond_middle_extreme (φ : Dual Diamond) :
    φ.val {false} = φ.val ∅ ∨ φ.val {false} = φ.val Set.univ := by
  have hm := φ.property.2.1 {false} {true}
  have hj := φ.property.1 {false} {true}
  have hmeet : ({false} : Set Bool) ∩ {true} = ∅ := by ext x; cases x <;> simp
  have hjoin : ({false} : Set Bool) ∪ {true} = Set.univ := by ext x; cases x <;> simp
  change φ.val ({false} ∩ {true}) = min (φ.val {false}) (φ.val {true}) at hm
  change φ.val ({false} ∪ {true}) = max (φ.val {false}) (φ.val {true}) at hj
  rw [hmeet] at hm
  rw [hjoin] at hj
  by_cases h : φ.val {false} ≤ φ.val {true}
  · exact Or.inl (hm.trans (min_eq_left h)).symm
  · exact Or.inr (hj.trans (max_eq_left (le_of_not_ge h))).symm

/-- The inclusion of the three-point chain into the diamond is injective and witnesses the
failure of injectivity of the induced map between free Banach lattices. -/
theorem diamond_injective_induced_not_injective :
    Function.Injective diamondInclusion ∧ ¬ Function.Injective (induced diamondInclusion) := by
  refine ⟨Subtype.val_injective, ?_⟩
  let a : diamondChain := ⟨∅, Or.inl rfl⟩
  let b : diamondChain := ⟨{false}, Or.inr (Or.inl rfl)⟩
  let c : diamondChain := ⟨Set.univ, Or.inr (Or.inr rfl)⟩
  let f : FBL diamondChain := (delta b - delta a) ⊓ (delta c - delta b)
  have hf : f ≠ 0 := by
    intro h
    have he := congrArg (fun g => repr g diamondMidpointDual) h
    simp only [f, repr_inf, repr_sub, repr_delta, repr_zero] at he
    norm_num [diamondMidpointDual, a, b, c, Set.ext_iff, Bool.forall_bool] at he
  have hzero : induced diamondInclusion f = 0 := by
    apply repr_injective
    funext φ
    rw [induced_repr, repr_zero]
    simp only [f, repr_inf, repr_sub, repr_delta]
    change min (φ.val {false} - φ.val ∅) (φ.val Set.univ - φ.val {false}) = 0
    have hle : φ.val ∅ ≤ φ.val Set.univ :=
      OrderHomClass.monotone (dualHom φ) (Set.empty_subset _)
    rcases diamond_middle_extreme φ with hm | hm
    · rw [hm, sub_self, min_eq_left (sub_nonneg.mpr hle)]
    · rw [hm, sub_self, min_eq_right (sub_nonneg.mpr hle)]
  intro hinj
  apply hf
  apply hinj
  rw [hzero, map_zero]

/-- The five-point lattice, with a new bottom below the diamond. -/
abbrev FivePoint := WithBot Diamond

/-- The five-point lattice, with a new bottom below the diamond has five elements. -/
theorem fivePoint_cardinality : Cardinal.mk FivePoint = 5 := by
  change Cardinal.mk (Option (Set Bool)) = 5
  rw [Cardinal.mk_option, Cardinal.mk_set, Cardinal.mk_bool]
  change (2 : Cardinal.{0}) ^ (Nat.cast 2 : Cardinal.{0}) + 1 = 5
  rw [Cardinal.power_natCast.{0}]
  norm_num [pow_two]

/-- The five-point lattice is not order-isomorphic to its opposite. -/
theorem fivePoint_not_selfDual : IsEmpty (FivePoint ≃o OrderDual FivePoint) := by
  refine ⟨fun e => ?_⟩
  have he0 : e (⊥ : FivePoint) = (⊤ : FivePoint) := map_bot e
  have hsmall : OrderDual.ofDual (e (oldBottom Bool)) < (⊤ : FivePoint) := by
    have h := e.strictMono (adjoined_endpoints_lt Bool)
    change OrderDual.ofDual (e (oldBottom Bool)) < OrderDual.ofDual (e (⊥ : FivePoint)) at h
    rwa [he0] at h
  have hupper (z : FivePoint) (hz : z < ⊤) : z ≤ OrderDual.ofDual (e (oldBottom Bool)) := by
    have hne : e.symm (OrderDual.toDual z) ≠ ⊥ := by
      intro h
      have hh := congrArg e h
      rw [e.apply_symm_apply, he0] at hh
      exact (ne_of_lt hz) hh
    have hl : oldBottom Bool ≤ e.symm (OrderDual.toDual z) := by
      cases heq : e.symm (OrderDual.toDual z) with
      | none => exact False.elim (hne heq)
      | some A => exact WithBot.coe_le_coe.mpr (Set.empty_subset A)
    have h := e.monotone hl
    change OrderDual.ofDual (e (e.symm (OrderDual.toDual z))) ≤
      OrderDual.ofDual (e (oldBottom Bool)) at h
    rw [e.apply_symm_apply] at h
    exact h
  have hfalse : (↑({false} : Set Bool) : FivePoint) < ⊤ := by
    apply WithBot.coe_lt_coe.mpr
    apply lt_of_le_of_ne (Set.subset_univ _)
    intro h
    have := congrArg (fun A : Set Bool => true ∈ A) h
    simp at this
  have htrue : (↑({true} : Set Bool) : FivePoint) < ⊤ := by
    apply WithBot.coe_lt_coe.mpr
    apply lt_of_le_of_ne (Set.subset_univ _)
    intro h
    have := congrArg (fun A : Set Bool => false ∈ A) h
    simp at this
  have hjoin : (↑({false} : Set Bool) : FivePoint) ⊔ ↑({true} : Set Bool) = ⊤ := by
    rw [← WithBot.coe_sup]
    apply congrArg WithBot.some
    ext x
    cases x <;> simp
  have h := sup_le (hupper _ hfalse) (hupper _ htrue)
  rw [hjoin] at h
  exact (not_le_of_gt hsmall) h

/-- The five-point lattice, with a new bottom below the diamond, has a free Banach lattice that
is isometric to that of its opposite. -/
theorem fivePoint_free_isometric_opposite :
    Nonempty (BanachLatEquiv (FBL FivePoint) (FBL (OrderDual FivePoint))) :=
  ⟨oppositeIsometry FivePoint⟩

end FBLOverLattice
