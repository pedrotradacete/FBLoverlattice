import FBLOverLattice.Order.OrderUnitNorm
import BanLat.AMSpace.Max

/-! # The uniform-constant strong Nakano property -/

noncomputable section
universe u v
namespace FBLOverLattice

/-- The strong Nakano property used in Corollary 3.3, with a uniform constant as clarified by the
author. Every nonempty norm-bounded upward-directed subset of the positive cone has a positive
upper bound of norm at most `C` times the supremum of its elements' norms. The constant `C ≥ 1`
is fixed for the space, independently of the subset. -/
def PaperStrongNakano (X : Type u) [NormedAddCommGroup X] [PartialOrder X] : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ A : Set X, A.Nonempty →
    (∀ x ∈ A, 0 ≤ x) → DirectedOn (· ≤ ·) A →
    (∃ R : ℝ, ∀ x ∈ A, ‖x‖ ≤ R) →
    ∃ b : X, 0 ≤ b ∧ (∀ x ∈ A, x ≤ b) ∧
      ‖b‖ ≤ C * sSup ((fun x : X => ‖x‖) '' A)

/-- Strong-unit implication used in the proof of Corollary 3.3: a strong order unit supplies uniform
norm-controlled upper bounds. -/
theorem paperStrongNakano_of_strongOrderUnit {X : Type u} [NormedAddCommGroup X]
    [Lattice X] [IsOrderedAddMonoid X] [BanachLattice X]
    (e : X) (he : StrongOrderUnit e) : PaperStrongNakano X := by
  obtain ⟨C, hC, hbound⟩ := strongOrderUnit_norm_bound e he
  refine ⟨max 1 (C * ‖e‖), le_max_left _ _, fun A hA hpos _ hb => ?_⟩
  have hbounded : BddAbove ((fun x : X => ‖x‖) '' A) := by
    obtain ⟨R, hR⟩ := hb
    exact ⟨R, fun _ ⟨x, hx, heq⟩ => heq ▸ hR x hx⟩
  have hR : 0 ≤ sSup ((fun x : X => ‖x‖) '' A) :=
    (norm_nonneg hA.choose).trans (le_csSup hbounded ⟨_, hA.choose_spec, rfl⟩)
  refine ⟨(C * sSup ((fun x : X => ‖x‖) '' A)) • e,
    smul_nonneg (mul_nonneg hC.le hR) he.1, ?_, ?_⟩
  · exact fun x hx => (le_abs_self x).trans ((hbound x).trans
      (smul_le_smul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_csSup hbounded ⟨x, hx, rfl⟩) hC.le) he.1))
  · simpa only [norm_smul, Real.norm_of_nonneg (mul_nonneg hC.le hR), mul_right_comm]
      using mul_le_mul_of_nonneg_right (le_max_right 1 (C * ‖e‖)) hR

/-- Section 3: the AM-space assertion used in Corollary 3.3, with the author's
uniform-constant upper-bound interpretation of the strong Nakano property. -/
theorem paperStrongNakano_iff_strongUnit_AM {X : Type u} [NormedAddCommGroup X]
    [Lattice X] [IsOrderedAddMonoid X] [AMSpace X] :
    PaperStrongNakano X ↔ ∃ x : X, StrongOrderUnit x := by
  refine ⟨?_, fun ⟨e, he⟩ => paperStrongNakano_of_strongOrderUnit e he⟩
  rintro ⟨C, _, hC⟩
  let A : Set X := {x | 0 ≤ x ∧ ‖x‖ ≤ 1}
  have hd : DirectedOn (· ≤ ·) A := fun x hx y hy =>
    ⟨x ⊔ y, ⟨le_sup_of_le_left hx.1,
      (AMSpace.norm_sup_eq_max_of_nonneg hx.1 hy.1).trans_le (max_le hx.2 hy.2)⟩,
      le_sup_left, le_sup_right⟩
  obtain ⟨b, hb, hub, _⟩ := hC A ⟨0, by simp [A]⟩ (fun _ hx => hx.1)
    hd ⟨1, fun _ hx => hx.2⟩
  refine ⟨b, hb, fun x => ?_⟩
  by_cases hx : x = 0
  · exact ⟨0, le_rfl, by simp [hx]⟩
  have hmem : ‖x‖⁻¹ • |x| ∈ A :=
    ⟨smul_nonneg (inv_nonneg.mpr (norm_nonneg x)) (abs_nonneg x), by
      simp [norm_smul, norm_abs_eq_norm, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  refine ⟨‖x‖, norm_nonneg x, ?_⟩
  simpa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)] using
    smul_le_smul_of_nonneg_left (hub _ hmem) (norm_nonneg x)

/-- AM-space transfer step in the proof of Corollary 3.3: the existence of a strong unit follows
from the Nakano property whenever the lattice is isomorphic to an AM-space. -/
theorem strongUnit_of_nakano_of_equiv_AM {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [BanachLattice X]
    [NormedAddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [AMSpace Y]
    (e : VecLatEquiv X Y) (h : PaperStrongNakano X) : ∃ x : X, StrongOrderUnit x := by
  obtain ⟨C, _, hC⟩ := h
  let A : Set X := {x | 0 ≤ x ∧ ‖e x‖ ≤ 1}
  have hd : DirectedOn (· ≤ ·) A := fun x hx y hy =>
    ⟨x ⊔ y, ⟨le_sup_of_le_left hx.1, by
      change ‖e.toVecLatHom (x ⊔ y)‖ ≤ 1
      rw [map_sup, AMSpace.norm_sup_eq_max_of_nonneg
        (e.toVecLatHom.map_nonneg hx.1) (e.toVecLatHom.map_nonneg hy.1)]
      exact max_le hx.2 hy.2⟩, le_sup_left, le_sup_right⟩
  have hbounded : ∃ R : ℝ, ∀ x ∈ A, ‖x‖ ≤ R := by
    refine ⟨‖e.symm.toVecLatHom.toContinuousLinearMap‖, fun x hx => ?_⟩
    have ht := e.symm.toVecLatHom.toContinuousLinearMap.le_opNorm (e x)
    change ‖e.toLinearEquiv.symm (e.toLinearEquiv x)‖ ≤
      ‖e.symm.toVecLatHom.toContinuousLinearMap‖ * ‖e x‖ at ht
    simp only [LinearEquiv.symm_apply_apply] at ht
    exact ht.trans (mul_le_of_le_one_right (norm_nonneg _) hx.2)
  obtain ⟨b, hb, hub, _⟩ := hC A ⟨0, by
    change 0 ≤ (0 : X) ∧ ‖e.toLinearEquiv 0‖ ≤ 1
    simp⟩ (fun _ hx => hx.1) hd hbounded
  refine ⟨b, hb, fun x => ?_⟩
  by_cases hx : x = 0
  · exact ⟨0, le_rfl, by simp [hx]⟩
  have hn : ‖e x‖ ≠ 0 := fun hn => hx (e.toLinearEquiv.injective
    ((norm_eq_zero.mp hn).trans e.toLinearEquiv.map_zero.symm))
  have hmem : ‖e x‖⁻¹ • |x| ∈ A := by
    refine ⟨smul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (abs_nonneg x), ?_⟩
    change ‖e.toVecLatHom (‖e x‖⁻¹ • |x|)‖ ≤ 1
    simp only [map_smul, VecLatHom.map_abs, norm_smul, norm_abs_eq_norm,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact (inv_mul_cancel₀ hn).le
  refine ⟨‖e x‖, norm_nonneg _, ?_⟩
  simpa [smul_smul, mul_inv_cancel₀ hn] using
    smul_le_smul_of_nonneg_left (hub _ hmem) (norm_nonneg (e x))

end FBLOverLattice
