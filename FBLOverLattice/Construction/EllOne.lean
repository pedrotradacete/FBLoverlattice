import BanLat.Free.FBL
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! Continuous linear extension of bounded families from the ell-one coordinate vectors. -/

noncomputable section

namespace FBLOverLattice

namespace EllOneExtension

variable {L X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

omit [CompleteSpace X] in
/-- Multiplying a norm-bounded family by scalars in `ℓ^1` gives an absolutely
summable family in the target normed space. -/
theorem summable_norm (T : L → X) {C : ℝ} (hT : ∀ i, ‖T i‖ ≤ C)
    (a : lp (fun _ : L => ℝ) 1) : Summable (fun i => ‖a i • T i‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((by simpa using a.2.summable : Summable (fun i => ‖a i‖)).mul_right C)
  intro i
  simpa only [norm_smul] using mul_le_mul_of_nonneg_left (hT i) (norm_nonneg (a i))

/--  Multiplying a norm-bounded family by scalars in `ℓ^1` converges in the complete target space. -/
theorem summable (T : L → X) {C : ℝ} (hT : ∀ i, ‖T i‖ ≤ C)
    (a : lp (fun _ : L => ℝ) 1) : Summable (fun i => a i • T i) :=
  (summable_norm T hT a).of_norm

/-- Extend a norm-bounded family on `L` linearly to an operator on `ℓ^1` by summing its scalar multiples. -/
def linear (T : L → X) {C : ℝ} (hT : ∀ i, ‖T i‖ ≤ C) :
    lp (fun _ : L => ℝ) 1 →ₗ[ℝ] X where
  toFun a := ∑' i, a i • T i
  map_add' a b := by
    simp only [lp.coeFn_add, Pi.add_apply, add_smul]
    exact (summable T hT a).tsum_add (summable T hT b)
  map_smul' c a := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply]
    exact (summable T hT a).tsum_const_smul c

/-- If every vector in the original family has norm at most `C`, then the linear extension has operator norm at most `C` on `ℓ^1`. -/
theorem norm_linear_le (T : L → X) {C : ℝ} (hT : ∀ i, ‖T i‖ ≤ C)
    (a : lp (fun _ : L => ℝ) 1) : ‖linear T hT a‖ ≤ C * ‖a‖ := by
  calc
    ‖linear T hT a‖ ≤ ∑' i, ‖a i • T i‖ :=
      norm_tsum_le_tsum_norm (summable_norm T hT a)
    _ ≤ ∑' i, ‖a i‖ * C := by
      apply Summable.tsum_le_tsum
      · intro i
        simpa only [norm_smul] using mul_le_mul_of_nonneg_left (hT i) (norm_nonneg (a i))
      · exact summable_norm T hT a
      · exact (by simpa using a.2.summable : Summable (fun i => ‖a i‖)).mul_right C
    _ = C * ‖a‖ := by
      rw [tsum_mul_right, lp.norm_eq_tsum_rpow (by simp)]
      simp [mul_comm]

/-- Bundle the `ℓ^1` extension as a continuous linear map. -/
def continuousLinear (T : L → X) {C : ℝ} (hT : ∀ i, ‖T i‖ ≤ C) :
    lp (fun _ : L => ℝ) 1 →L[ℝ] X :=
  (linear T hT).mkContinuous C (norm_linear_le T hT)

/-- On a single supported coefficient, the `ℓ^1` extension returns the
corresponding scalar multiple of the prescribed vector. -/
@[simp] theorem continuousLinear_single [DecidableEq L] (T : L → X) {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C) (i : L) (r : ℝ) :
    continuousLinear T hT (lp.single 1 i r) = r • T i := by
  change (∑' j, (lp.single (E := fun _ : L => ℝ) 1 i r) j • T j) = _
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    simp [lp.single_apply, hj]

omit [CompleteSpace X] in
/-- Continuous linear maps on `ℓ^1` are determined by the values on the unit coordinate vectors. -/
theorem continuousLinear_ext [DecidableEq L]
    (S T : lp (fun _ : L => ℝ) 1 →L[ℝ] X)
    (h : ∀ i, S (lp.single 1 i 1) = T (lp.single 1 i 1)) : S = T := by
  ext a
  have hsingle (i : L) : S (lp.single 1 i (a i)) = T (lp.single 1 i (a i)) := by
    have heq : lp.single 1 i (a i) = a i • lp.single (E := fun _ : L => ℝ) 1 i 1 := by
      ext j
      simp [lp.single_apply, Pi.single_apply]
    rw [heq, map_smul, map_smul, h i]
  have hS := S.hasSum (lp.hasSum_single (by simp) a)
  have heq : (fun i => S (lp.single 1 i (a i))) =
      (fun i => T (lp.single 1 i (a i))) := funext hsingle
  rw [heq] at hS
  exact hS.unique (T.hasSum (lp.hasSum_single (by simp) a))

end EllOneExtension

end FBLOverLattice
