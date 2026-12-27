import FBLOverLattice.Construction.Basic
import BanLat.Pi

/-! Coordinate descriptions of ell-one dual admissibility and free-set norm tests. -/

noncomputable section

open scoped BigOperators ENNReal

namespace FBLOverLattice

namespace FreeSetDual

variable {L : Type*}

/-- The coefficient of a bounded linear functional on `\ell^1(L)` at the unit vector corresponding
to `x`. -/
def coefficient (φ : StrongDual ℝ (EllOne L)) (x : L) : ℝ := by
  classical
  exact φ (lp.single 1 x 1)

/-- The coefficient of a bounded linear functional on `\ell^1(L)` scales with scalar multiplication
for every `x : L`. -/
@[simp] theorem coefficient_smul (r : ℝ) (φ : StrongDual ℝ (EllOne L)) (x : L) :
    coefficient (r • φ) x = r * coefficient φ x := by
  classical
  rfl

/-- Each coordinate coefficient is bounded in absolute value by the functional norm. -/
theorem abs_coefficient_le (φ : StrongDual ℝ (EllOne L)) (x : L) :
    |coefficient φ x| ≤ ‖φ‖ := by
  classical
  simpa [coefficient, lp.norm_single (by simp : (0 : ℝ≥0∞) < 1)] using
    φ.le_opNorm (lp.single 1 x 1)

/-- A uniform bound on the coefficients bounds the ell-one functional norm. -/
theorem norm_le_of_coefficients (φ : StrongDual ℝ (EllOne L)) {C : ℝ}
    (hC : 0 ≤ C) (hφ : ∀ x, |coefficient φ x| ≤ C) : ‖φ‖ ≤ C := by
  classical
  let T := EllOneExtension.continuousLinear (coefficient φ)
    (show ∀ x, ‖coefficient φ x‖ ≤ C from hφ)
  have heq : φ = T := by
    apply EllOneExtension.continuousLinear_ext
    intro x
    simp [T, coefficient]
  rw [heq]
  exact T.opNorm_le_bound hC (EllOneExtension.norm_linear_le (coefficient φ) hφ)

/-- Admissibility for a finite family of functionals on `\ell^1(L)` is
equivalent to the coordinatewise bound on the sums of the absolute values of their coefficients. -/
theorem normAdmissible_iff {n : ℕ} (φ : Fin n → StrongDual ℝ (EllOne L)) :
    FBLp.NormAdmissible 1 φ ↔ ∀ x, ∑ i, |coefficient (φ i) x| ≤ 1 := by
  classical
  constructor
  · intro h x
    have ht := FBLp.normAdmissible_eval_le_norm 1 φ h (lp.single 1 x 1)
    simpa [coefficient, PiLp.norm_eq_of_L1,
      lp.norm_single (by simp : (0 : ℝ≥0∞) < 1)] using ht
  · intro h
    let T : L → PiLp 1 (fun _ : Fin n => ℝ) :=
      fun x => WithLp.toLp 1 (fun i => coefficient (φ i) x)
    have hT : ∀ x, ‖T x‖ ≤ 1 := by
      intro x
      simpa [T, PiLp.norm_eq_of_L1] using h x
    let S := EllOneExtension.continuousLinear T hT
    have heq (i : Fin n) : (PiLp.proj 1 (fun _ : Fin n => ℝ) i).comp S = φ i := by
      apply EllOneExtension.continuousLinear_ext
      intro x
      simp [S, T, coefficient]
    intro a ha
    have hSa : S a = WithLp.toLp 1 (fun i => φ i a) := by
      ext i
      exact DFunLike.congr_fun (heq i) a
    rw [← hSa]
    exact (EllOneExtension.norm_linear_le T hT a).trans (by simpa using ha)

/-- A bound on all admissible finite-family functionals on `\ell^1(L)` bounds the norm
of an element of the free Banach lattice over the set `L`. -/
theorem norm_le_of_tests (f : FreeSet L) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (φ : Fin n → StrongDual ℝ (EllOne L)),
      (∀ x, ∑ i, |coefficient (φ i) x| ≤ 1) → ∑ i, |f (φ i)| ≤ C) :
    ‖f‖ ≤ C := by
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [← FBLp.freeNormExt_eq_norm 1 f, FBLp.freeNormExt, ite_eq_right (by simp)]
  refine iSup_le fun n => iSup_le fun φ => iSup_le fun hφ => ?_
  apply ENNReal.ofReal_le_ofReal
  simpa [PiLp.norm_eq_of_L1] using h n φ ((normAdmissible_iff φ).mp hφ)

/-- Every admissible finite family of functionals on `\ell^1(L)` gives a sum of absolute values
of evaluations bounded by the norm of the free Banach lattice over the set `L`. -/
theorem test_le_norm (f : FreeSet L) {n : ℕ}
    (φ : Fin n → StrongDual ℝ (EllOne L))
    (hφ : ∀ x, ∑ i, |coefficient (φ i) x| ≤ 1) :
    ∑ i, |f (φ i)| ≤ ‖f‖ := by
  simpa [PiLp.norm_eq_of_L1] using
    FBLp.norm_eval_le 1 f φ ((normAdmissible_iff φ).mpr hφ)

/-- For a finite generating set `L`, the sum of the norms in an admissible family
of functionals on `\ell^1(L)` is bounded by the cardinality of `L`. -/
theorem sum_norm_le_card [Fintype L] {n : ℕ}
    (φ : Fin n → StrongDual ℝ (EllOne L))
    (hφ : ∀ x, ∑ i, |coefficient (φ i) x| ≤ 1) :
    ∑ i, ‖φ i‖ ≤ Fintype.card L := by
  classical
  calc
    ∑ i, ‖φ i‖ ≤ ∑ i, ∑ x, |coefficient (φ i) x| := by
      apply Finset.sum_le_sum
      intro i hi
      apply norm_le_of_coefficients _
        (Finset.sum_nonneg fun x _ => abs_nonneg (coefficient (φ i) x))
      intro x
      exact Finset.single_le_sum (fun y _ => abs_nonneg (coefficient (φ i) y))
        (Finset.mem_univ x)
    _ = ∑ x, ∑ i, |coefficient (φ i) x| := Finset.sum_comm
    _ ≤ ∑ _x : L, (1 : ℝ) := Finset.sum_le_sum fun x _ => hφ x
    _ = Fintype.card L := by simp

/-- For finite `L`, a uniform bound on evaluations on the dual unit ball `B_{\ell^1(L)}^*` bounds
the free Banach lattice norm by that constant times the cardinality of `L`. -/
theorem norm_le_card_mul_bound [Fintype L] (f : FreeSet L) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ φ : StrongDual ℝ (EllOne L), ‖φ‖ ≤ 1 → |f φ| ≤ C) :
    ‖f‖ ≤ Fintype.card L * C := by
  have heval (φ : StrongDual ℝ (EllOne L)) : |f φ| ≤ ‖φ‖ * C := by
    have hnorm : ‖‖φ‖⁻¹ • φ‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall φ)
    have hscale : ‖φ‖ • (‖φ‖⁻¹ • φ) = φ := by
      by_cases hφ : φ = 0
      · simp [hφ]
      · simp [smul_smul, norm_ne_zero_iff.mpr hφ]
    calc
      |f φ| = |f (‖φ‖ • (‖φ‖⁻¹ • φ))| := congrArg (fun ψ => |f ψ|) hscale.symm
      _ = ‖φ‖ * |f (‖φ‖⁻¹ • φ)| := by
        rw [f.1.2.1 _ (norm_nonneg _) _, abs_mul, abs_norm]
      _ ≤ ‖φ‖ * C := mul_le_mul_of_nonneg_left (hf _ hnorm) (norm_nonneg _)
  apply norm_le_of_tests f (mul_nonneg (Nat.cast_nonneg _) hC)
  intro n φ hφ
  calc
    ∑ i, |f (φ i)| ≤ ∑ i, ‖φ i‖ * C := Finset.sum_le_sum fun i _ => heval (φ i)
    _ = (∑ i, ‖φ i‖) * C := (Finset.sum_mul ..).symm
    _ ≤ Fintype.card L * C := mul_le_mul_of_nonneg_right (sum_norm_le_card φ hφ) hC

end FreeSetDual

end FBLOverLattice
