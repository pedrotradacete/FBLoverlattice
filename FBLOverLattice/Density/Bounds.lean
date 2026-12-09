import FBLOverLattice.Representation.NormEquivalence
import FBLOverLattice.Density.Generation
import Mathlib.Order.Interval.Set.Infinite

/-! # Density estimates for free Banach lattices and their intervals -/

noncomputable section
open TopologicalSpace

universe u
namespace FBLOverLattice

/-- Separation estimate in the proof of Theorem 4.1 and Proposition 4.3: distinct elements of a
distributive lattice give canonical generators at norm distance at least one, using a separating
scalar lattice homomorphism. -/
theorem delta_separation {L : Type u} [DistribLattice L] (x y : L) (hxy : x ≠ y) :
    1 ≤ ‖delta x - delta y‖ := by
  let : Nonempty L := ⟨x⟩
  have hsep (a b : L) (h : ¬ b ≤ a) : 1 ≤ ‖delta a - delta b‖ := by
    obtain ⟨φ, ha, hb, hφ⟩ := exists_separating_latticeHom a b h
    let ψ : Dual L := ⟨φ, map_sup φ, map_inf φ,
      fun z => (abs_of_nonneg (hφ z).1).trans_le (hφ z).2⟩
    have hn := abs_repr_le_norm (delta a - delta b) ψ
    rw [repr_sub, repr_delta, repr_delta] at hn
    change |φ a - φ b| ≤ ‖delta a - delta b‖ at hn
    simpa only [ha, hb, zero_sub, abs_neg, abs_one] using hn
  by_cases h : y ≤ x
  · simpa only [norm_sub_rev] using hsep y x (fun h' => hxy (le_antisymm h' h))
  · exact hsep x y h

/-- Theorem 4.1, upper bound: the generating set bounds the density character of the free lattice by
`max aleph0 |L|`, through rational lattice expressions. -/
theorem density_FBL_upper (L : Type u) [Lattice L] :
    densityCharacter (FBL L) ≤ max Cardinal.aleph0 (Cardinal.mk L) :=
  RationalLatticeExpressions.density_le_of_generated_dense delta (dense_FVL L)

/-- Theorem 4.1 (`thm:density`): for a nonempty distributive lattice, the density character of its
free Banach lattice is exactly `max aleph0 |L|`. -/
theorem density_FBL_eq (L : Type u) [DistribLattice L] [Nonempty L] :
    densityCharacter (FBL L) = max Cardinal.aleph0 (Cardinal.mk L) := by
  apply le_antisymm (density_FBL_upper L)
  have hne : delta (Classical.arbitrary L) ≠ (0 : FBL L) := by
    intro h
    have hn := BasicProofs.norm_delta (Classical.arbitrary L)
    rw [h, norm_zero] at hn
    norm_num at hn
  let : Infinite (FBL L) := Infinite.of_injective
    (fun r : ℝ => r • delta (Classical.arbitrary L)) (smul_left_injective ℝ hne)
  exact max_le (aleph0_le_densityCharacter _) <|
    mk_le_densityCharacter_of_pairwise_le_dist delta zero_lt_one
      (fun x y h => by simpa only [dist_eq_norm] using delta_separation x y h)

/-- Free-set density formula recalled in the proof of Theorem 4.1: the free Banach lattice on a
nonempty set has density character exactly `max aleph0 |L|`. -/
theorem density_FreeSet_eq (L : Type u) [Nonempty L] :
    densityCharacter (FreeSet L) = max Cardinal.aleph0 (Cardinal.mk L) := by
  have hd : Dense (VectorSublattice.generated (Set.range (setGenerator : L → FreeSet L)) :
      Set (FreeSet L)) := by
    let Y := VectorSublattice.generated (Set.range (setGenerator : L → FreeSet L))
    have hY := freeSet_closed_sublattice Y.topologicalClosure Y.isClosed_topologicalClosure
      (fun i => Y.le_topologicalClosure (VectorSublattice.subset_generated _ ⟨i, rfl⟩))
    intro f
    change f ∈ Y.topologicalClosure
    rw [hY]
    exact VectorSublattice.mem_top
  apply le_antisymm (RationalLatticeExpressions.density_le_of_generated_dense setGenerator hd)
  classical
  have hn (i : L) : ‖setGenerator i‖ = 1 := by
    change ‖_root_.FBL.of (lp.single (E := fun _ : L => ℝ) 1 i 1)‖ = 1
    rw [_root_.FBL.norm_of, lp.norm_single (by simp)]
    simp
  have hne : setGenerator (Classical.arbitrary L) ≠ (0 : FreeSet L) := by
    intro h
    have hz := hn (Classical.arbitrary L)
    rw [h, norm_zero] at hz
    norm_num at hz
  let : Infinite (FreeSet L) := Infinite.of_injective
    (fun r : ℝ => r • setGenerator (Classical.arbitrary L)) (smul_left_injective ℝ hne)
  apply max_le (aleph0_le_densityCharacter _)
  apply mk_le_densityCharacter_of_pairwise_le_dist setGenerator zero_lt_one
  intro x y hxy
  let T : L → ℝ := fun i => if i = x then 1 else 0
  have hT : IsBoundedMap T := ⟨1, by intro i; dsimp [T]; split <;> norm_num⟩
  obtain ⟨S, hS, _⟩ := exists_unique_freeSet_lift T hT
  have hnorm : ‖S‖ ≤ 1 := hS.2.2.trans_le (ciSup_le (fun i => by
    dsimp [T]
    split <;> norm_num))
  have h := S.le_opNorm (setGenerator x - setGenerator y)
  rw [map_sub, hS.2.1, hS.2.1] at h
  have hs : ‖T x - T y‖ = 1 := by simp [T, Ne.symm hxy]
  rw [hs] at h
  exact h.trans <| by
    rw [dist_eq_norm]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg (setGenerator x - setGenerator y))

/-- Line-segment argument used in the proof of Proposition 4.3: a nondegenerate order interval in a
real normed vector lattice is infinite, since it contains the line segment between its
endpoints. -/
theorem infinite_orderInterval {X : Type u} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [NormedVectorLattice X] {a b : X} (h : a < b) :
    Infinite (Set.Icc a b) := by
  let : Infinite (Set.Icc (0 : ℝ) 1) := Set.Icc.infinite zero_lt_one
  let F : Set.Icc (0 : ℝ) 1 → Set.Icc a b := fun t =>
    ⟨a + t.val • (b - a),
      le_add_of_nonneg_right (smul_nonneg t.property.1 (sub_nonneg.mpr h.le)), by
        have ht := smul_le_smul_of_nonneg_right t.property.2 (sub_nonneg.mpr h.le)
        calc
          a + t.val • (b - a) ≤ a + (1 : ℝ) • (b - a) := add_le_add le_rfl ht
          _ = b := by rw [one_smul]; abel⟩
  apply Infinite.of_injective F
  intro s t hst
  apply Subtype.ext
  have heq := congrArg (fun z : Set.Icc a b => z.val) hst
  exact smul_left_injective ℝ (sub_ne_zero.mpr (ne_of_gt h)) (add_left_cancel heq)

/-- Proposition 4.3, lower bound: the interval between two distinct canonical generators has density
character at least `max aleph0 |[a, b]|`, by separation of the generators it contains. -/
theorem interval_density_lower {L : Type u} [DistribLattice L] [Nonempty L]
    (a b : L) (h : a < b) :
    max Cardinal.aleph0 (Cardinal.mk (Set.Icc a b)) ≤
      densityCharacter (Set.Icc (delta a) (delta b)) := by
  have hab : delta a < delta b := lt_of_le_of_ne (OrderHomClass.monotone delta h.le)
    (fun heq => (ne_of_lt h) (delta_injective heq))
  let : Infinite (Set.Icc (delta a) (delta b)) := infinite_orderInterval hab
  apply max_le (aleph0_le_densityCharacter _)
  let F : Set.Icc a b → Set.Icc (delta a) (delta b) := fun x =>
    ⟨delta x.val, OrderHomClass.monotone delta x.property.1,
      OrderHomClass.monotone delta x.property.2⟩
  apply mk_le_densityCharacter_of_pairwise_le_dist F zero_lt_one
  intro x y hxy
  change 1 ≤ dist (delta x.val) (delta y.val)
  rw [dist_eq_norm]
  exact delta_separation x.val y.val (fun h => hxy (Subtype.ext h))

end FBLOverLattice
