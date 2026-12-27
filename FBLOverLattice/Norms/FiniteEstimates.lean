import FBLOverLattice.Representation.Core

/-! # Finite weighted tests and perturbations of the free norm -/

noncomputable section
open scoped BigOperators ENNReal
namespace FBLOverLattice

/-- Nonnegative weights can be absorbed into elements of `Dual L` by a positively homogeneous
function, so weighted admissible tests are bounded by its finite-family norm. -/
theorem weighted_admissible_family_le_freeNorm {L : Type*} [Lattice L]
    (f : Dual L → ℝ) (hf : PositivelyHomogeneous f) (hfin : freeENorm f ≠ ⊤)
    {n : ℕ} (φ : Fin n → Dual L) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hadm : ∀ x, ∑ i, r i * |(φ i).val x| ≤ 1) :
    ∑ i, r i * |f (φ i)| ≤ freeNorm f := by
  let ψ : Fin n → Dual L := fun i => ⟨fun x => r i * (φ i).val x,
    fun x y => (congrArg (fun z => r i * z) ((φ i).property.1 x y)).trans
      (mul_max_of_nonneg _ _ (hr i)),
    fun x y => (congrArg (fun z => r i * z) ((φ i).property.2.1 x y)).trans
      (mul_min_of_nonneg _ _ (hr i)),
    fun x => by
      rw [abs_mul, abs_of_nonneg (hr i)]
      exact (Finset.single_le_sum (fun j _ => mul_nonneg (hr j) (abs_nonneg ((φ j).val x)))
        (Finset.mem_univ i)).trans (hadm x)⟩
  have hψ : Admissible ψ := by
    intro x
    simpa only [ψ, abs_mul, abs_of_nonneg (hr _)] using hadm x
  have heval (i : Fin n) : f (ψ i) = r i * f (φ i) :=
    hf (r i) (hr i) (φ i) (ψ i) (fun _ => rfl)
  have h : (∑ i, ENNReal.ofReal |f (ψ i)|) ≤ freeENorm f :=
    le_iSup_of_le n (le_iSup_of_le ψ (le_iSup_of_le hψ le_rfl))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (f (ψ i)))] at h
  have ht := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mpr h
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ => abs_nonneg _))] at ht
  simp only [heval, abs_mul, abs_of_nonneg (hr _)] at ht
  exact ht

/-- A weighted family on `Dual L` with coordinate sum bound by `D > 0` yields sum of absolute
values of the function evaluated at those points, bounded by `D` times its free norm. -/
theorem weighted_family_le_freeNorm {L : Type*} [Lattice L]
    (f : Dual L → ℝ) (hf : PositivelyHomogeneous f) (hfin : freeENorm f ≠ ⊤)
    {n : ℕ} (φ : Fin n → Dual L) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    {D : ℝ} (hD : 0 < D) (hbound : ∀ x, ∑ i, r i * |(φ i).val x| ≤ D) :
    ∑ i, r i * |f (φ i)| ≤ D * freeNorm f := by
  have hnorm : ∀ x, ∑ i, (r i / D) * |(φ i).val x| ≤ 1 := by
    intro x
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    exact (div_le_one hD).mpr (hbound x)
  have h := weighted_admissible_family_le_freeNorm f hf hfin φ (fun i => r i / D)
    (fun i => div_nonneg (hr i) hD.le) hnorm
  simp only [div_mul_eq_mul_div, ← Finset.sum_div] at h
  exact ((div_le_iff₀ hD).mp h).trans_eq (mul_comm _ _)

/-- For admissible weighted unit-boundary points in a finite coordinate set,
the total weight is at most the number of coordinates. -/
theorem admissible_sphere_weights_le_card {L : Type*} [Fintype L]
    {n : ℕ} (u : Fin n → L → ℝ) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hsphere : ∀ i, ∃ x, |u i x| = 1)
    (hadm : ∀ x, ∑ i, r i * |u i x| ≤ 1) :
    ∑ i, r i ≤ (Fintype.card L : ℝ) := by
  have hterm (i : Fin n) : r i ≤ ∑ x, r i * |u i x| := by
    obtain ⟨x, hx⟩ := hsphere i
    calc
      r i = r i * |u i x| := by rw [hx, mul_one]
      _ ≤ ∑ x, r i * |u i x| :=
        Finset.single_le_sum (fun y _ => mul_nonneg (hr i) (abs_nonneg (u i y))) (Finset.mem_univ x)
  calc
    (∑ i, r i) ≤ ∑ i, ∑ x, r i * |u i x| := Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ x, ∑ i, r i * |u i x| := Finset.sum_comm
    _ ≤ ∑ _x : L, (1 : ℝ) := Finset.sum_le_sum fun x _ => hadm x
    _ = (Fintype.card L : ℝ) := by simp

/-- Perturbing an admissible weighted family by at most `δ` in each coordinate
and `η` in each tested value gives the explicit error bound
`(1 + R * δ) * freeNorm f + R * η`, where `R` bounds its total weight. -/
theorem weighted_family_perturbation_bound {L : Type*} [Lattice L]
    (f : Dual L → ℝ) (hf : PositivelyHomogeneous f) (hfin : freeENorm f ≠ ⊤)
    {n : ℕ} (φ : Fin n → Dual L) (u : Fin n → L → ℝ)
    (a r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    {R δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hmass : ∑ i, r i ≤ R)
    (hadm : ∀ x, ∑ i, r i * |u i x| ≤ 1)
    (hnear : ∀ i, 0 < r i → ∀ x, |(φ i).val x - u i x| ≤ δ)
    (hvalue : ∀ i, 0 < r i → |a i| ≤ |f (φ i)| + η) :
    ∑ i, r i * |a i| ≤ (1 + R * δ) * freeNorm f + R * η := by
  have hR : 0 ≤ R := (Finset.sum_nonneg fun i _ => hr i).trans hmass
  have hD : 0 < 1 + R * δ := by positivity
  have hcoord (i : Fin n) (x : L) :
      r i * |(φ i).val x| ≤ r i * (|u i x| + δ) := by
    by_cases hi : r i = 0
    · simp [hi]
    have hpos : 0 < r i := lt_of_le_of_ne (hr i) (Ne.symm hi)
    apply mul_le_mul_of_nonneg_left _ (hr i)
    calc
      |(φ i).val x| = |u i x + ((φ i).val x - u i x)| := by congr 1; ring
      _ ≤ |u i x| + |(φ i).val x - u i x| := abs_add_le _ _
      _ ≤ |u i x| + δ := add_le_add le_rfl (hnear i hpos x)
  have hbound (x : L) : ∑ i, r i * |(φ i).val x| ≤ 1 + R * δ := by
    calc
      (∑ i, r i * |(φ i).val x|) ≤ ∑ i, r i * (|u i x| + δ) :=
        Finset.sum_le_sum fun i _ => hcoord i x
      _ = (∑ i, r i * |u i x|) + (∑ i, r i) * δ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ 1 + R * δ := add_le_add (hadm x) (mul_le_mul_of_nonneg_right hmass hδ)
  calc
    (∑ i, r i * |a i|) ≤ ∑ i, r i * (|f (φ i)| + η) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : r i = 0
      · simp [hi]
      exact mul_le_mul_of_nonneg_left (hvalue i (lt_of_le_of_ne (hr i) (Ne.symm hi))) (hr i)
    _ = (∑ i, r i * |f (φ i)|) + (∑ i, r i) * η := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ (1 + R * δ) * freeNorm f + R * η :=
      add_le_add (weighted_family_le_freeNorm f hf hfin φ r hr hD hbound)
        (mul_le_mul_of_nonneg_right hmass hη)

end FBLOverLattice
