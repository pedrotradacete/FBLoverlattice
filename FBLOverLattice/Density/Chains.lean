import FBLOverLattice.Representation.NormEquivalence
import FBLOverLattice.Construction.Expressions
import FBLOverLattice.Operators.Opposite
import BanLat.OrderDense
import Mathlib.Order.PartialSups

/-! # Obstructions to order density on unbounded chains -/

noncomputable section
universe u
namespace FBLOverLattice

/-- Construction in the converse proof of Theorem 4.9: the lattice homomorphism cutting a chain at a
given point. -/
def chainCutDual {L : Type u} [LinearOrder L] (a : L) : Dual L :=
  ⟨fun x => if x < a then 0 else 1, by
    have hm : Monotone (fun x : L => if x < a then (0 : ℝ) else 1) := by
      intro x y hxy
      dsimp only
      by_cases hx : x < a
      · rw [ite_eq_left hx]
        split_ifs <;> norm_num
      · have hy : ¬ y < a := fun hy => hx (lt_of_le_of_lt hxy hy)
        simp only [ite_eq_right hx, ite_eq_right hy, le_refl]
    exact ⟨hm.map_sup, hm.map_inf, fun x => by dsimp only; split_ifs <;> norm_num⟩⟩

/-- Construction in the converse proof of Theorem 4.9: convex combinations of dual homomorphisms on
a chain. -/
def chainDualCombination {L : Type u} [LinearOrder L]
    (φ ψ : Dual L) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Dual L :=
  ⟨fun x => t * φ.val x + (1 - t) * ψ.val x, by
    have hm : Monotone (fun x => t * φ.val x + (1 - t) * ψ.val x) := by
      intro x y hxy
      exact add_le_add
        (mul_le_mul_of_nonneg_left (OrderHomClass.monotone (dualHom φ) hxy) ht.1)
        (mul_le_mul_of_nonneg_left (OrderHomClass.monotone (dualHom ψ) hxy) (sub_nonneg.mpr ht.2))
    refine ⟨hm.map_sup, hm.map_inf, fun x => ?_⟩
    calc
      |t * φ.val x + (1 - t) * ψ.val x| ≤ |t * φ.val x| + |(1 - t) * ψ.val x| := abs_add_le _ _
      _ = t * |φ.val x| + (1 - t) * |ψ.val x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      _ ≤ t * 1 + (1 - t) * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (φ.property.2.2 x) ht.1)
        (mul_le_mul_of_nonneg_left (ψ.property.2.2 x) (sub_nonneg.mpr ht.2))
      _ = 1 := by ring⟩

/-- Construction in the converse proof of Theorem 4.9: the positive obstruction associated with an
unbounded increasing sequence. The sum uses `n+1` to match the source's sum starting at one. -/
def orderDensityObstruction {L : Type u} [Lattice L] (s : ℕ → L)
    (α : ℕ → ℝ) : FBL L :=
  (|delta (s 0)| - ∑' n : ℕ, α n • |delta (s (n + 1))|) ⊔ 0

/-- Convergence step in the converse proof of Theorem 4.9: the obstruction series converges in the
free norm. -/
theorem obstruction_series_summable {L : Type u} [Lattice L]
    (s : ℕ → L) (α : ℕ → ℝ) (hα : Summable α) :
    Summable (fun n => α n • |delta (s (n + 1))|) := by
  apply hα.norm.of_norm_bounded
  intro n
  rw [norm_smul, norm_abs_eq_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_delta_le_one _)

/-- Obstruction formula in the converse proof of Theorem 4.9: evaluation of the obstruction is the
positive part of the first coordinate modulus minus the weighted sum of the remaining coordinate
moduli. -/
theorem repr_orderDensityObstruction {L : Type u} [Lattice L] [Nonempty L]
    (s : ℕ → L) (α : ℕ → ℝ) (hα : Summable α) (φ : Dual L) :
    repr (orderDensityObstruction s α) φ =
      max (|φ.val (s 0)| - ∑' n : ℕ, α n * |φ.val (s (n + 1))|) 0 := by
  have habs (f : FBL L) : repr |f| φ = |repr f φ| :=
    (VecLatHom.ofIsVecLatHom _ (repr_isVecLatHom φ)).map_abs f
  have hsum := (evalCLM φ).map_tsum (obstruction_series_summable s α hα)
  change repr (∑' n, α n • |delta (s (n + 1))|) φ =
    ∑' n, repr (α n • |delta (s (n + 1))|) φ at hsum
  simp only [repr_smul, habs, repr_delta] at hsum
  simp only [orderDensityObstruction, repr_sup, repr_sub, habs, repr_delta,
    repr_zero, hsum]

/-- A lattice-linear expression is positively homogeneous in all of its scalar inputs together. -/
private theorem eval_tuple_smul {n : ℕ} (x : Fin n → ℝ) (t : LLexpr n)
    (r : ℝ) (hr : 0 ≤ r) :
    LLexpr.eval (fun i => r * x i) t = r * LLexpr.eval x t := by
  let S : VecLatHom ℝ ℝ :=
    { toLinearMap := r • LinearMap.id
      map_sup' := fun x y => nonneg_smul_sup x y r hr
      map_inf' := fun x y => nonneg_smul_inf x y r hr }
  exact (LLexpr.map_eval S x t).symm

/-- Obstruction argument in the converse proof of Theorem 4.9: no positive algebraic element is
dominated by this obstruction. -/
theorem orderDensityObstruction_properties {L : Type u} [LinearOrder L]
    [Nonempty L] (s : ℕ → L) (hs : Monotone s) (hb : ¬ BddAbove (Set.range s))
    (α : ℕ → ℝ) (hα : ∀ n, 0 < α n) (hS : Summable α) (hSum : (∑' n, α n) < 1) :
    0 < orderDensityObstruction s α ∧
      ∀ g : FBL L, g ∈ FVL L → 0 ≤ g → g ≤ orderDensityObstruction s α → g = 0 := by
  have hf0 : 0 ≤ orderDensityObstruction s α := le_sup_right
  have hfne : orderDensityObstruction s α ≠ 0 := by
    intro hf
    have heval := repr_orderDensityObstruction s α hS (constantDual L 1 (by norm_num))
    rw [hf, repr_zero] at heval
    simp only [constantDual, abs_one, mul_one] at heval
    have := le_max_left (1 - ∑' n, α n) 0
    rw [← heval] at this
    linarith
  refine ⟨lt_of_le_of_ne hf0 (Ne.symm hfne), ?_⟩
  intro g hg hg0 hgf
  by_contra hgzero
  have hex : ∃ φ : Dual L, 0 < repr g φ := by
    by_contra h
    push Not at h
    apply hgzero
    apply le_antisymm _ hg0
    apply (le_iff_repr_le _ _).mpr
    intro φ
    simpa only [repr_zero] using h φ
  obtain ⟨φ, hgφ⟩ := hex
  obtain ⟨n, x, expr, hexpr⟩ := exists_FVL_expression g hg
  obtain ⟨v, hv⟩ := (Set.finite_range x).bddAbove
  obtain ⟨z, ⟨j, rfl⟩, hj⟩ := not_bddAbove_iff.mp hb (v ⊔ s 0)
  have hj0 : j ≠ 0 := by
    intro hj0
    subst j
    exact (not_lt_of_ge le_sup_right) hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hs0 : s 0 < s (k + 1) := by
    apply lt_of_le_of_ne (hs (Nat.zero_le _))
    intro heq
    rw [← heq] at hj
    exact (not_lt_of_ge le_sup_right) hj
  have hxi (i : Fin n) : x i < s (k + 1) :=
    lt_of_le_of_lt ((hv ⟨i, rfl⟩).trans le_sup_left) hj
  let ψ := chainCutDual (s (k + 1))
  let r : ℝ := min (1 / 4) (α k / 4)
  have hr : 0 < r := lt_min (by norm_num) (div_pos (hα k) (by norm_num))
  have hr4 : r ≤ 1 / 4 := min_le_left _ _
  have hra : r ≤ α k / 4 := min_le_right _ _
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.le, by linarith⟩
  let ζ := chainDualCombination φ ψ r hr01
  have hz0 : ζ.val (s 0) = r * φ.val (s 0) := by
    simp [ζ, ψ, chainDualCombination, chainCutDual, hs0]
  have hzk : ζ.val (s (k + 1)) = r * φ.val (s (k + 1)) + (1 - r) := by
    simp [ζ, ψ, chainDualCombination, chainCutDual]
  have hzx (i : Fin n) : ζ.val (x i) = r * φ.val (x i) := by
    simp [ζ, ψ, chainDualCombination, chainCutDual, hxi]
  have hgeval (η : Dual L) : repr g η = LLexpr.eval (fun i => η.val (x i)) expr := by
    rw [← hexpr]
    have he := LLexpr.map_eval (VecLatHom.ofIsVecLatHom _ (repr_isVecLatHom η))
      (fun i => delta (x i)) expr
    change repr (LLexpr.eval (fun i => delta (x i)) expr) η =
      LLexpr.eval (fun i => repr (delta (x i)) η) expr at he
    simpa only [repr_delta] using he
  have hgz : 0 < repr g ζ := by
    rw [hgeval, show (fun i => ζ.val (x i)) = (fun i => r * φ.val (x i)) from funext hzx,
      eval_tuple_smul _ _ _ hr.le, ← hgeval]
    exact mul_pos hr hgφ
  have hsum : Summable (fun m => α m * |ζ.val (s (m + 1))|) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (hα m).le (abs_nonneg _))
      (fun m => mul_le_of_le_one_right (hα m).le (ζ.property.2.2 _)) hS
  have hterm := hsum.le_tsum k (fun m _ => mul_nonneg (hα m).le (abs_nonneg _))
  have hz0le : |ζ.val (s 0)| ≤ r := by
    rw [hz0, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (φ.property.2.2 _)
  have hzkle : 1 / 2 ≤ |ζ.val (s (k + 1))| := by
    have hp := (abs_le.mp (φ.property.2.2 (s (k + 1)))).1
    have ht := mul_le_mul_of_nonneg_left hp hr.le
    have ha := le_abs_self (ζ.val (s (k + 1)))
    nlinarith
  have hznonpos : |ζ.val (s 0)| - ∑' m, α m * |ζ.val (s (m + 1))| ≤ 0 := by
    have ht := mul_le_mul_of_nonneg_left hzkle (hα k).le
    nlinarith
  have hfz : repr (orderDensityObstruction s α) ζ = 0 := by
    rw [repr_orderDensityObstruction s α hS, max_eq_right hznonpos]
  have hle := (le_iff_repr_le _ _).mp hgf ζ
  rw [hfz] at hle
  exact (not_lt_of_ge hle) hgz

/-- Theorem 4.9, upper-bound part of the converse for chains: for a chain, order density of the
algebraic free lattice forces every countable subset of the generating lattice to have an upper
bound. -/
theorem countable_bddAbove_of_orderDense_FVL {L : Type u} [LinearOrder L] [Nonempty L]
    (hd : (FVL L).IsOrderDense) (A : Set L) (hA : A.Countable) : BddAbove A := by
  by_contra hbound
  obtain ⟨v, hv⟩ := Set.countable_iff_exists_subset_range.mp hA
  let s : ℕ → L := partialSups v
  have hs : Monotone s := (partialSups v).monotone
  have hsunbounded : ¬ BddAbove (Set.range s) := by
    rintro ⟨b, hb⟩
    apply hbound
    refine ⟨b, fun a ha => ?_⟩
    obtain ⟨n, rfl⟩ := hv ha
    exact (le_partialSups v n).trans (hb ⟨n, rfl⟩)
  let α : ℕ → ℝ := fun n => (1 / 4) * (1 / 2) ^ n
  have hα : ∀ n, 0 < α n := by intro n; dsimp [α]; positivity
  have hS : Summable α := summable_geometric_two.mul_left (1 / 4)
  have hsum : (∑' n, α n) < 1 := by
    simp only [α, tsum_mul_left, tsum_geometric_two]
    norm_num
  obtain ⟨hfpos, hob⟩ := orderDensityObstruction_properties s hs hsunbounded α hα hS hsum
  obtain ⟨g, hg, hgpos, hgf⟩ := hd hfpos
  have hg0 := hob g hg hgpos.le hgf
  exact (ne_of_gt hgpos) hg0

/-- The lattice isometry to the free lattice on the opposite order preserves algebraic generation. -/
theorem oppositeOperator_mem_FVL {L : Type u} [Lattice L] [Nonempty L]
    (f : FBL L) (hf : f ∈ FVL L) : oppositeOperator L f ∈ FVL (OrderDual L) := by
  let S := VecLatHom.ofIsVecLatHom (oppositeOperator L) (oppositeOperator_isVecLatHom L)
  let Y : VectorSublattice (FBL L) :=
    { toSubmodule := (FVL (OrderDual L)).toSubmodule.comap S.toLinearMap
      sup_mem' := by
        intro a b ha hb
        change S (a ⊔ b) ∈ FVL (OrderDual L)
        rw [map_sup]
        exact (FVL (OrderDual L)).sup_mem ha hb }
  have hgen : FVL L ≤ Y := VectorSublattice.generated_le (by
    rintro _ ⟨x, rfl⟩
    change oppositeOperator L (delta x) ∈ FVL (OrderDual L)
    rw [oppositeOperator_delta]
    exact (FVL (OrderDual L)).neg_mem (VectorSublattice.subset_generated _ ⟨x, rfl⟩))
  exact hgen hf

set_option maxHeartbeats 800000 in
/-- Order density of the algebraic free lattice is preserved on passing to the opposite lattice. -/
theorem orderDense_FVL_opposite {L : Type u} [Lattice L] [Nonempty L]
    (hd : (FVL L).IsOrderDense) : (FVL (OrderDual L)).IsOrderDense := by
  have hpos {K : Type u} [Lattice K] [Nonempty K] {f : FBL K} (hf : 0 < f) :
      0 < oppositeOperator K f := by
    have hn : 0 ≤ oppositeOperator K f :=
      (VecLatHom.ofIsVecLatHom _ (oppositeOperator_isVecLatHom K)).map_nonneg hf.le
    apply lt_of_le_of_ne hn
    intro heq
    have hinv := DFunLike.congr_fun (oppositeOperator_inverse K) f
    change oppositeOperator (OrderDual K) (oppositeOperator K f) = f at hinv
    rw [← heq, map_zero] at hinv
    exact (ne_of_gt hf) hinv.symm
  intro f hf
  obtain ⟨g, hg, hgpos, hgf⟩ := hd (hpos (K := OrderDual L) hf)
  refine ⟨oppositeOperator L g, oppositeOperator_mem_FVL (L := L) g hg,
    hpos (K := L) hgpos, ?_⟩
  have hle := (VecLatHom.ofIsVecLatHom _ (oppositeOperator_isVecLatHom L)).monotone hgf
  have hinv := DFunLike.congr_fun (oppositeOperator_inverse (OrderDual L)) f
  change oppositeOperator L (oppositeOperator (OrderDual L) f) = f at hinv
  exact hle.trans_eq hinv

/-- Theorem 4.9, lower-bound part of the converse for chains: for a chain, order density also forces
every countable subset to have a lower bound, by applying the upper-bound result to the opposite
order. -/
theorem countable_bddBelow_of_orderDense_FVL {L : Type u} [LinearOrder L] [Nonempty L]
    (hd : (FVL L).IsOrderDense) (A : Set L) (hA : A.Countable) : BddBelow A :=
  countable_bddAbove_of_orderDense_FVL (L := OrderDual L) (orderDense_FVL_opposite hd) A hA

end FBLOverLattice
