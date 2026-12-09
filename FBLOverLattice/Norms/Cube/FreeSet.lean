import FBLOverLattice.Norms.Cube.Basic
import FBLOverLattice.Norms.Cube.Dual

/-! The cube representation and exact admissible-family norm of the free lattice on a set. -/

noncomputable section

open scoped BigOperators ENNReal

namespace FBLOverLattice

variable {L : Type*}

/-- The bounded coordinates of a cube point define a functional on real ell-one. -/
def cubeDual (ξ : SetCube L) : StrongDual ℝ (EllOne L) :=
  EllOneExtension.continuousLinear ξ.val
    (show ∀ x, ‖ξ.val x‖ ≤ 1 from ξ.property)

/-- The ell-one functional associated with a cube point has exactly its coordinate values. -/
@[simp] theorem cubeDual_coefficient (ξ : SetCube L) (x : L) :
    FreeSetDual.coefficient (cubeDual ξ) x = ξ.val x := by
  classical
  simp [FreeSetDual.coefficient, cubeDual]

/-- Every cube point determines a functional in the closed unit ball of the ell-one dual. -/
theorem norm_cubeDual_le_one (ξ : SetCube L) : ‖cubeDual ξ‖ ≤ 1 := by
  apply FreeSetDual.norm_le_of_coefficients _ zero_le_one
  intro x
  simpa using ξ.property x

/-- An ell-one functional is recovered from the cube point having its coordinate coefficients. -/
theorem cubeDual_eq_of_coefficients (φ : StrongDual ℝ (EllOne L))
    (ξ : SetCube L) (hξ : ∀ x, ξ.val x = FreeSetDual.coefficient φ x) : cubeDual ξ = φ := by
  classical
  apply EllOneExtension.continuousLinear_ext
  intro x
  exact (cubeDual_coefficient ξ x).trans (hξ x)

/-- Restriction of the free-set function model to the coordinate cube. -/
def setRepr (f : FreeSet L) (ξ : SetCube L) : ℝ := f (cubeDual ξ)

/-- A free-set generator is represented by the corresponding cube coordinate. -/
@[simp] theorem setRepr_generator (x : L) (ξ : SetCube L) :
    setRepr (setGenerator x) ξ = ξ.val x := cubeDual_coefficient ξ x

/-- The zero element of the free-set lattice is represented by the zero function. -/
@[simp] theorem setRepr_zero (ξ : SetCube L) : setRepr (0 : FreeSet L) ξ = 0 := rfl
/-- The cube representation sends addition to pointwise addition. -/
@[simp] theorem setRepr_add (f g : FreeSet L) (ξ : SetCube L) :
    setRepr (f + g) ξ = setRepr f ξ + setRepr g ξ := rfl
/-- The cube representation commutes with real scalar multiplication. -/
@[simp] theorem setRepr_smul (r : ℝ) (f : FreeSet L) (ξ : SetCube L) :
    setRepr (r • f) ξ = r * setRepr f ξ := rfl
/-- The cube representation commutes with negation. -/
@[simp] theorem setRepr_neg (f : FreeSet L) (ξ : SetCube L) :
    setRepr (-f) ξ = -setRepr f ξ := rfl
/-- The cube representation sends subtraction to pointwise subtraction. -/
@[simp] theorem setRepr_sub (f g : FreeSet L) (ξ : SetCube L) :
    setRepr (f - g) ξ = setRepr f ξ - setRepr g ξ := rfl
/-- The cube representation sends the lattice supremum to the pointwise maximum. -/
@[simp] theorem setRepr_sup (f g : FreeSet L) (ξ : SetCube L) :
    setRepr (f ⊔ g) ξ = setRepr f ξ ⊔ setRepr g ξ := rfl
/-- The cube representation sends the lattice infimum to the pointwise minimum. -/
@[simp] theorem setRepr_inf (f g : FreeSet L) (ξ : SetCube L) :
    setRepr (f ⊓ g) ξ = setRepr f ξ ⊓ setRepr g ξ := rfl

/-- A coordinate projection bundled as a continuous real-valued function on the cube. -/
def cubeCoordinate (x : L) : C(SetCube L, ℝ) :=
  ⟨fun ξ => ξ.val x, (continuous_apply x).comp continuous_subtype_val⟩

/-- All coordinate functions have uniform norm at most one, so they form a bounded generating map. -/
theorem cubeCoordinate_bounded : IsBoundedMap (cubeCoordinate : L → C(SetCube L, ℝ)) :=
  ⟨1, fun x => (ContinuousMap.norm_le _ zero_le_one).mpr fun ξ => ξ.property x⟩

/-- The continuous linear lattice map from the free-set lattice to continuous cube
functions obtained by extending the coordinate functions. -/
def freeSetCubeMap [Nonempty L] : FreeSet L →L[ℝ] C(SetCube L, ℝ) :=
  (exists_unique_freeSet_lift cubeCoordinate cubeCoordinate_bounded).choose

/-- The coordinate extension into continuous cube functions preserves both lattice operations. -/
theorem freeSetCubeMap_isVecLatHom [Nonempty L] :
    IsVecLatHom (freeSetCubeMap (L := L)) :=
  (exists_unique_freeSet_lift cubeCoordinate cubeCoordinate_bounded).choose_spec.1.1

/-- The coordinate extension agrees with the prescribed coordinate function on every generator. -/
@[simp] theorem freeSetCubeMap_generator [Nonempty L] (x : L) :
    freeSetCubeMap (setGenerator x) = cubeCoordinate x :=
  (exists_unique_freeSet_lift cubeCoordinate cubeCoordinate_bounded).choose_spec.1.2.1 x

/-- The continuous cube model agrees pointwise with evaluation at the associated ell-one functional. -/
@[simp] theorem freeSetCubeMap_apply [Nonempty L] (f : FreeSet L) (ξ : SetCube L) :
    freeSetCubeMap f ξ = setRepr f ξ := by
  have heq : (ContinuousMap.evalCLM ℝ ξ).comp freeSetCubeMap =
      (FBLp.evalVecLatHom 1 (cubeDual ξ)).toContinuousLinearMap := by
    apply set_hom_ext
    · exact {
        map_add := ((ContinuousMap.evalCLM ℝ ξ).comp freeSetCubeMap).map_add
        map_smul := ((ContinuousMap.evalCLM ℝ ξ).comp freeSetCubeMap).map_smul
        map_sup' := fun a b => congrArg (fun h : C(SetCube L, ℝ) => h ξ)
          (freeSetCubeMap_isVecLatHom.map_sup' a b)
        map_inf' := fun a b => congrArg (fun h : C(SetCube L, ℝ) => h ξ)
          (freeSetCubeMap_isVecLatHom.map_inf' a b) }
    · exact (FBLp.evalVecLatHom 1 (cubeDual ξ)).isVecLatHom
    · intro x
      change freeSetCubeMap (setGenerator x) ξ = setRepr (setGenerator x) ξ
      simp [cubeCoordinate]
  exact DFunLike.congr_fun heq f

/-- Represented free-set elements are positively homogeneous wherever scaling stays inside the cube. -/
theorem setRepr_homogeneous (f : FreeSet L) : CubePositivelyHomogeneous (setRepr f) := by
  intro r hr ξ η hξη
  have heq : cubeDual η = r • cubeDual ξ := by
    classical
    apply EllOneExtension.continuousLinear_ext
    intro x
    change FreeSetDual.coefficient (cubeDual η) x =
      FreeSetDual.coefficient (r • cubeDual ξ) x
    simpa using hξη x
  change f (cubeDual η) = r * f (cubeDual ξ)
  rw [heq]
  exact f.1.2.1 r hr (cubeDual ξ)

/-- BanLat's free-set norm equals the extended admissible-family norm on the cube.
This exact identity concerns the free object on a set, before imposing lattice relations. -/
theorem cubeENorm_setRepr (f : FreeSet L) : cubeENorm (setRepr f) = ENNReal.ofReal ‖f‖ := by
  classical
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun ξ => iSup_le fun hξ => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (setRepr f (ξ i)))]
    apply ENNReal.ofReal_le_ofReal
    exact FreeSetDual.test_le_norm f (fun i => cubeDual (ξ i)) (by simpa [CubeAdmissible] using hξ)
  · rw [← FBLp.freeNormExt_eq_norm 1 f, FBLp.freeNormExt, ite_eq_right (by simp)]
    refine iSup_le fun n => iSup_le fun φ => iSup_le fun hφ => ?_
    have hc := (FreeSetDual.normAdmissible_iff φ).mp hφ
    let ξ : Fin n → SetCube L := fun i => ⟨FreeSetDual.coefficient (φ i), fun x =>
      (Finset.single_le_sum (fun j _ => abs_nonneg (FreeSetDual.coefficient (φ j) x))
        (Finset.mem_univ i)).trans (hc x)⟩
    have heq (i : Fin n) : cubeDual (ξ i) = φ i :=
      cubeDual_eq_of_coefficients (φ i) (ξ i) (fun _ => rfl)
    have hval : (fun i => f (φ i)) = fun i => setRepr f (ξ i) := by
      funext i
      simp [setRepr, heq]
    rw [hval]
    simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (setRepr f (ξ i)))]
    exact le_iSup_of_le n (le_iSup_of_le ξ (le_iSup_of_le hc le_rfl))

/-- For a finite nonempty generating set, the free-set norm is bounded by its
cardinality times the uniform norm of the cube representation. -/
theorem freeSet_norm_le_card_mul_cube [Fintype L] [Nonempty L] (f : FreeSet L) :
    ‖f‖ ≤ Fintype.card L * ‖freeSetCubeMap f‖ := by
  apply FreeSetDual.norm_le_card_mul_bound f (norm_nonneg _)
  intro φ hφ
  let ξ : SetCube L := ⟨FreeSetDual.coefficient φ,
    fun x => (FreeSetDual.abs_coefficient_le φ x).trans hφ⟩
  have heq : cubeDual ξ = φ := cubeDual_eq_of_coefficients φ ξ (fun _ => rfl)
  have h := ContinuousMap.norm_coe_le_norm (freeSetCubeMap f) ξ
  simpa [setRepr, heq] using h

/-- Any positively homogeneous function on the cube can be matched at two
prescribed points by the representation of a free-set element. -/
theorem exists_setRepr_interpolating_pair (f : SetCube L → ℝ)
    (hh : CubePositivelyHomogeneous f) (φ ψ : SetCube L) :
    ∃ g : FreeSet L, setRepr g φ = f φ ∧ setRepr g ψ = f ψ := by
  classical
  have hfzero (θ : SetCube L) (hθ : ∀ x, θ.val x = 0) : f θ = 0 := by
    have h := hh 0 (le_refl 0) θ θ (fun x => by simp [hθ x])
    simpa only [zero_mul] using h
  by_cases hφ : ∀ x, φ.val x = 0
  · by_cases hψ : ∀ x, ψ.val x = 0
    · exact ⟨0, by simp [hfzero φ hφ, hfzero ψ hψ]⟩
    · obtain ⟨a, ha⟩ := not_forall.mp hψ
      refine ⟨(f ψ / ψ.val a) • setGenerator a, ?_, ?_⟩
      · simp [hφ a, hfzero φ hφ]
      · simp [div_mul_cancel₀ _ ha]
  · obtain ⟨a, ha⟩ := not_forall.mp hφ
    let z : FreeSet L := (φ.val a)⁻¹ • setGenerator a
    let r : ℝ := ψ.val a / φ.val a
    have hzφ : setRepr z φ = 1 := by simp [z, ha]
    have hzψ : setRepr z ψ = r := by simp [z, r, div_eq_mul_inv, mul_comm]
    by_cases hdep : ∀ x, ψ.val x = r * φ.val x
    · by_cases hr : 0 ≤ r
      · refine ⟨f φ • z, by simp [hzφ], ?_⟩
        rw [setRepr_smul, hzψ, hh r hr φ ψ hdep, mul_comm]
      · have hrneg : r < 0 := lt_of_not_ge hr
        refine ⟨f φ • (z ⊔ 0) + (f ψ / (-r)) • ((-z) ⊔ 0), ?_, ?_⟩
        · simp [hzφ]
        · simp only [setRepr_add, setRepr_smul, setRepr_sup, setRepr_zero, setRepr_neg, hzψ]
          rw [sup_eq_right.mpr hrneg.le, sup_eq_left.mpr (neg_nonneg.mpr hrneg.le)]
          rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hrneg))]
    · obtain ⟨b, hb⟩ := not_forall.mp hdep
      let w : FreeSet L := setGenerator b - (φ.val b) • z
      let d : ℝ := ψ.val b - φ.val b * r
      have hd : d ≠ 0 := by simpa [d, sub_eq_zero, mul_comm] using hb
      have hwφ : setRepr w φ = 0 := by simp [w, hzφ]
      have hwψ : setRepr w ψ = d := by simp [w, d, hzψ]
      refine ⟨f φ • z + ((f ψ - f φ * r) / d) • w, ?_, ?_⟩
      · simp [hzφ, hwφ]
      · simp only [setRepr_add, setRepr_smul, hzψ, hwψ, div_mul_cancel₀ _ hd]
        ring

/-- On a finite cube every continuous positively homogeneous function is represented
by an element of the free Banach lattice on its coordinate set. -/
theorem exists_setRepr_of_continuous_homogeneous [Fintype L] [Nonempty L]
    (f : SetCube L → ℝ) (hc : Continuous f) (hh : CubePositivelyHomogeneous f) :
    ∃ g : FreeSet L, setRepr g = f := by
  let R : FreeSet L →L[ℝ] C(SetCube L, ℝ) := freeSetCubeMap
  have hanti : AntilipschitzWith (Fintype.card L) R := by
    apply AntilipschitzWith.of_le_mul_dist
    intro g h
    simp only [dist_eq_norm, ← map_sub, NNReal.coe_natCast]
    exact freeSet_norm_le_card_mul_cube (g - h)
  have hclosed : IsClosed (Set.range R) := hanti.isClosed_range R.uniformContinuous
  have happrox : (⟨f, hc⟩ : C(SetCube L, ℝ)) ∈ closure (Set.range R) := by
    refine mem_closure_of_pairwise_interpolation (Set.range R) ⟨R 0, 0, rfl⟩ ?_ ?_ ⟨f, hc⟩ ?_
    · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
      exact ⟨g ⊓ h, ContinuousMap.ext fun ξ => by simp [R]⟩
    · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
      exact ⟨g ⊔ h, ContinuousMap.ext fun ξ => by simp [R]⟩
    · intro φ ψ
      obtain ⟨g, hgφ, hgψ⟩ := exists_setRepr_interpolating_pair f hh φ ψ
      exact ⟨R g, ⟨g, rfl⟩, by simpa [R] using hgφ, by simpa [R] using hgψ⟩
  rw [hclosed.closure_eq] at happrox
  obtain ⟨g, hg⟩ := happrox
  refine ⟨g, ?_⟩
  funext ξ
  have h := congrArg (fun h : C(SetCube L, ℝ) => h ξ) hg
  simpa [R] using h

/-- Passing to the quotient restricts the free-set cube representation to points
that are lattice characters. -/
theorem repr_quotientMap_eq_setRepr [Lattice L] [Nonempty L]
    (g : FreeSet L) (φ : Dual L) :
    repr (quotientMap L g) φ = setRepr g (dualInCube φ) := by
  have heq : (evalCLM φ).comp (quotientMap L).toContinuousLinearMap =
      (FBLp.evalVecLatHom 1 (cubeDual (dualInCube φ))).toContinuousLinearMap := by
    apply set_hom_ext
    · exact ((VecLatHom.ofIsVecLatHom (evalCLM φ) (repr_isVecLatHom φ)).comp
        (quotientMap L)).isVecLatHom
    · exact (FBLp.evalVecLatHom 1 (cubeDual (dualInCube φ))).isVecLatHom
    · intro x
      change repr (delta x) φ = setRepr (setGenerator x) (dualInCube φ)
      simp [dualInCube, repr_delta]
  exact DFunLike.congr_fun heq g

/-- A cube extension with a controlled free norm gives the corresponding quotient-norm bound. -/
theorem norm_le_of_cube_extension [Fintype L] [Lattice L] [Nonempty L]
    (f : FBL L) (h : C(SetCube L, ℝ)) (hh : CubePositivelyHomogeneous h)
    (heq : ∀ φ : Dual L, h (dualInCube φ) = repr f φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : cubeENorm h ≤ ENNReal.ofReal C) : ‖f‖ ≤ C := by
  obtain ⟨g, hg⟩ := exists_setRepr_of_continuous_homogeneous h h.continuous hh
  have hquot : quotientMap L g = f := by
    apply repr_injective
    funext φ
    rw [repr_quotientMap_eq_setRepr, hg]
    exact heq φ
  have hnorm : ‖g‖ ≤ C := by
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    rw [← cubeENorm_setRepr, hg]
    exact hbound
  calc
    ‖f‖ = ‖quotientMap L g‖ := congrArg norm hquot.symm
    _ ≤ ‖g‖ := Submodule.Quotient.norm_mk_le _ _
    _ ≤ C := hnorm

end FBLOverLattice
