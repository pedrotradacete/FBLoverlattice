import FBLOverLattice.Norms.Cube.Basic
import FBLOverLattice.Norms.Cube.Dual

/-! The cube representation and exact admissible-family norm of the free lattice on a set. -/

noncomputable section

open scoped BigOperators ENNReal

namespace FBLOverLattice

variable {L : Type*}

/-- An element of the cube `[-1, 1] ^ L` defines a continuous linear functional on `\ell^1(L)`. -/
def cubeDual (ξ : SetCube L) : StrongDual ℝ (EllOne L) :=
  EllOneExtension.continuousLinear ξ.val
    (show ∀ x, ‖ξ.val x‖ ≤ 1 from ξ.property)

/-- The linear functional on `\ell^1(L)` associated with a cube point has exactly its coordinate values. -/
@[simp] theorem cubeDual_coefficient (ξ : SetCube L) (x : L) :
    FreeSetDual.coefficient (cubeDual ξ) x = ξ.val x := by
  classical
  simp [FreeSetDual.coefficient, cubeDual]

/-- Every cube point in `[-1, 1] ^ L` determines a linear functional on `\ell^1(L)` of norm less than or equal to one. -/
theorem norm_cubeDual_le_one (ξ : SetCube L) : ‖cubeDual ξ‖ ≤ 1 := by
  apply FreeSetDual.norm_le_of_coefficients _ zero_le_one
  intro x
  simpa using ξ.property x

/-- A functional on `\ell^1(L)` is recovered from the cube point having its coordinate
coefficients. -/
theorem cubeDual_eq_of_coefficients (φ : StrongDual ℝ (EllOne L))
    (ξ : SetCube L) (hξ : ∀ x, ξ.val x = FreeSetDual.coefficient φ x) : cubeDual ξ = φ := by
  classical
  apply EllOneExtension.continuousLinear_ext
  intro x
  exact (cubeDual_coefficient ξ x).trans (hξ x)

/-- The value of an element of the free Banach lattice over a the set `L` at a cube point in `[-1, 1] ^ L`. -/
def setRepr (f : FreeSet L) (ξ : SetCube L) : ℝ := f (cubeDual ξ)

/-- The value of a generator of the free Banach lattice over a the set `L` at a cube point in `[-1, 1] ^ L`. -/
@[simp] theorem setRepr_generator (x : L) (ξ : SetCube L) :
    setRepr (setGenerator x) ξ = ξ.val x := cubeDual_coefficient ξ x

/-- The zero element of the free Banach lattice over the set `L` is represented by the zero function. -/
@[simp] theorem setRepr_zero (ξ : SetCube L) : setRepr (0 : FreeSet L) ξ = 0 := rfl
/-- The representation of the free Banach lattice over the set `L` as functions on the cube
`[-1, 1] ^ L` sends addition to pointwise addition. -/
@[simp] theorem setRepr_add (f g : FreeSet L) (ξ : SetCube L) :
    setRepr (f + g) ξ = setRepr f ξ + setRepr g ξ := rfl
/-- The representation of the free Banach lattice over the set `L` as functions on the cube
`[-1, 1] ^ L` commutes with real scalar multiplication. -/
@[simp] theorem setRepr_smul (r : ℝ) (f : FreeSet L) (ξ : SetCube L) :
    setRepr (r • f) ξ = r * setRepr f ξ := rfl
/-- The representation of the free Banach lattice over the set `L` as functions on the cube
`[-1, 1] ^ L` commutes with negation. -/
@[simp] theorem setRepr_neg (f : FreeSet L) (ξ : SetCube L) :
    setRepr (-f) ξ = -setRepr f ξ := rfl
/-- The representation of the free Banach lattice over the set `L` as functions on the cube
`[-1, 1] ^ L` sends subtraction to pointwise subtraction. -/
@[simp] theorem setRepr_sub (f g : FreeSet L) (ξ : SetCube L) :
    setRepr (f - g) ξ = setRepr f ξ - setRepr g ξ := rfl
/-- The representation of the free Banach lattice over the set `L` as functions on the cube
`[-1, 1] ^ L` sends the lattice supremum to the pointwise maximum. -/
@[simp] theorem setRepr_sup (f g : FreeSet L) (ξ : SetCube L) :
    setRepr (f ⊔ g) ξ = setRepr f ξ ⊔ setRepr g ξ := rfl
/-- The representation of the free Banach lattice over the set `L` as functions on the cube
`[-1, 1] ^ L` sends the lattice infimum to the pointwise minimum. -/
@[simp] theorem setRepr_inf (f g : FreeSet L) (ξ : SetCube L) :
    setRepr (f ⊓ g) ξ = setRepr f ξ ⊓ setRepr g ξ := rfl

/-- A coordinate projection bundled as a continuous real-valued function on the cube `[-1, 1] ^ L`. -/
def cubeCoordinate (x : L) : C(SetCube L, ℝ) :=
  ⟨fun ξ => ξ.val x, (continuous_apply x).comp continuous_subtype_val⟩

/-- The family of coordinate projections define a bounded map from the set `L` to the space of
continuous functions on the cube `[-1, 1] ^ L`. -/
theorem cubeCoordinate_bounded : IsBoundedMap (cubeCoordinate : L → C(SetCube L, ℝ)) :=
  ⟨1, fun x => (ContinuousMap.norm_le _ zero_le_one).mpr fun ξ => ξ.property x⟩

/-- The unique extension to the free Banach lattice over a set of the map sending `x : L` to the corresponding coordinate projection as
a continuous function on the cube `[-1, 1] ^ L`. -/
def freeSetCubeMap [Nonempty L] : FreeSet L →L[ℝ] C(SetCube L, ℝ) :=
  (exists_unique_freeSet_lift cubeCoordinate cubeCoordinate_bounded).choose

/-- The unique extension to the free Banach lattice over a set of the map sending `x : L` to the corresponding coordinate projection as
a continuous function on the cube `[-1, 1] ^ L` is a vector lattice homomorphism. -/
theorem freeSetCubeMap_isVecLatHom [Nonempty L] :
    IsVecLatHom (freeSetCubeMap (L := L)) :=
  (exists_unique_freeSet_lift cubeCoordinate cubeCoordinate_bounded).choose_spec.1.1

/-- The coordinate extension agrees with the prescribed coordinate function on every generator. -/
@[simp] theorem freeSetCubeMap_generator [Nonempty L] (x : L) :
    freeSetCubeMap (setGenerator x) = cubeCoordinate x :=
  (exists_unique_freeSet_lift cubeCoordinate cubeCoordinate_bounded).choose_spec.1.2.1 x

/-- The value of an element of the free Banach lattice over a set `L` on a point in the cube `[-1, 1] ^ L`
agrees pointwise with evaluation at the associated functional. -/
@[simp] theorem freeSetCubeMap_apply [Nonempty L] (f : FreeSet L) (ξ : SetCube L) :
    freeSetCubeMap f ξ = setRepr f ξ := by
  have heq : (ContinuousMap.evalCLM ℝ ξ).comp freeSetCubeMap =
      (FBLp.evalVecLatHom 1 (cubeDual ξ)).toContinuousLinearMap := by
    apply set_hom_ext
    · let V := VecLatHom.ofIsVecLatHom _ (freeSetCubeMap_isVecLatHom (L := L))
      exact IsVecLatHom.of_abs ((ContinuousMap.evalCLM ℝ ξ).comp freeSetCubeMap).toLinearMap.isLinear
        (fun x => congrArg (fun h : C(SetCube L, ℝ) => h ξ) (V.map_abs x))
    · exact (FBLp.evalVecLatHom 1 (cubeDual ξ)).isVecLatHom
    · intro x
      change freeSetCubeMap (setGenerator x) ξ = setRepr (setGenerator x) ξ
      simp [cubeCoordinate]
  exact DFunLike.congr_fun heq f

/-- Representation of elements of the free Banach lattice over a set `L` are positively
homogeneous wherever scaling stays inside the cube. -/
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

/-- The norm of thefree Banach lattice over a set `L` norm equals the extended admissible-family norm on the cube. -/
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

/-- For a finite nonempty generating set, the norm in the free Banach lattice over a set `L` is bounded by the
cardinality of `L` times the uniform norm of the representation of the function on the cube `[-1, 1] ^ L`. -/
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
prescribed points by the representation of an element in the free Banach lattice over a set `L`. -/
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

/-- For a finite `L` every continuous positively homogeneous function on the cube `[-1, 1] ^ L`
is represented by an element of the free Banach lattice over `L`. -/
theorem exists_setRepr_of_continuous_homogeneous [Fintype L] [Nonempty L]
    (f : SetCube L → ℝ) (hc : Continuous f) (hh : CubePositivelyHomogeneous f) :
    ∃ g : FreeSet L, setRepr g = f := by
  let R : FreeSet L →L[ℝ] C(SetCube L, ℝ) := freeSetCubeMap
  let V := VecLatHom.ofIsVecLatHom R freeSetCubeMap_isVecLatHom
  have hanti : AntilipschitzWith (Fintype.card L) R :=
    R.antilipschitz_of_bound (fun g => by
      simpa only [NNReal.coe_natCast, R] using freeSet_norm_le_card_mul_cube g)
  have hclosed : IsClosed (Set.range R) := hanti.isClosed_range R.uniformContinuous
  have happrox : (⟨f, hc⟩ : C(SetCube L, ℝ)) ∈ closure (Set.range R) := by
    refine mem_closure_of_pairwise_interpolation (Set.range R) ⟨R 0, 0, rfl⟩
      (fun _ hg _ hk => V.range.inf_mem hg hk) (fun _ hg _ hk => V.range.sup_mem hg hk)
      ⟨f, hc⟩ ?_
    intro φ ψ
    obtain ⟨g, hgφ, hgψ⟩ := exists_setRepr_interpolating_pair f hh φ ψ
    exact ⟨R g, ⟨g, rfl⟩, by simpa [R] using hgφ, by simpa [R] using hgψ⟩
  rw [hclosed.closure_eq] at happrox
  obtain ⟨g, hg⟩ := happrox
  refine ⟨g, ?_⟩
  funext ξ
  have h := congrArg (fun h : C(SetCube L, ℝ) => h ξ) hg
  simpa [R] using h

/-- Passing to the quotient from the free Banach lattice over the set `L` to the free Banach
lattice over the lattice `L` restricts the functional representation to points that in `Dual L`. -/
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

/-- A cube extension of `f : FBL L` for finite `L` with a controlled free norm gives the corresponding quotient
free-norm bound. -/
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
