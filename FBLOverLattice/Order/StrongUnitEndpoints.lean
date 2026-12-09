import FBLOverLattice.Representation.EndpointBounds
import FBLOverLattice.Order.OrderUnitNorm

/-! # Necessity of endpoints for a strong unit -/

noncomputable section
namespace FBLOverLattice

/-- Vanishing step in the proof of Theorem 3.2: a character vanishing on a generating subset also
vanishes on its entire algebraically generated vector sublattice. -/
theorem repr_zero_of_generated {L : Type*} [Lattice L] [Nonempty L]
    {A : Set L} {g : FBL L}
    (hg : g ∈ VectorSublattice.generated (delta '' A))
    (φ : Dual L) (hφ : ∀ x ∈ A, φ.val x = 0) : repr g φ = 0 := by
  let K : VectorSublattice (FBL L) := {
    toSubmodule := (evalCLM φ).ker
    sup_mem' := by
      intro x y hx hy
      change repr x φ = 0 at hx
      change repr y φ = 0 at hy
      change repr (x ⊔ y) φ = 0
      rw [repr_sup, hx, hy, sup_idem] }
  have hgen : VectorSublattice.generated (delta '' A) ≤ K :=
    VectorSublattice.generated_le (by
      rintro _ ⟨x, hx, rfl⟩
      change repr (delta x) φ = 0
      rw [repr_delta]
      exact hφ x hx)
  exact hgen hg

/-- Theorem 3.2, converse: a strong order unit in the free lattice on a distributive lattice forces
the generating lattice to have both a minimum and a maximum. -/
theorem strongOrderUnit_has_endpoints {L : Type*} [DistribLattice L] [Nonempty L]
    (f : FBL L) (hf : StrongOrderUnit f) : ∃ a b : L, ∀ x, a ≤ x ∧ x ≤ b := by
  classical
  obtain ⟨C, hC, hbound⟩ := strongOrderUnit_norm_bound f hf
  let F := C • f
  have hdom (x : L) : |delta x| ≤ F :=
    (hbound (delta x)).trans (smul_le_smul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_delta_le_one x) hC.le) hf.1)
  obtain ⟨g, hg, hdist⟩ := (dense_FVL L).exists_dist_lt F zero_lt_one
  obtain ⟨A, hA⟩ := FVL_finite_support g hg
  have hkill (φ : Dual L) (hφ : ∀ x ∈ A, φ.val x = 0) (y : L) : |φ.val y| < 1 := by
    have hzero : repr g φ = 0 := repr_zero_of_generated hA φ hφ
    have hv : |φ.val y| ≤ repr F φ := by
      have h := (le_iff_repr_le _ _).mp (hdom y) φ
      simpa only [repr_abs, repr_delta] using h
    have hsmall : |repr F φ| < 1 := by
      calc
        |repr F φ| = |repr (F - g) φ| := by rw [repr_sub, hzero, sub_zero]
        _ ≤ ‖F - g‖ := abs_repr_le_norm _ _
        _ < 1 := by simpa only [dist_eq_norm] using hdist
    exact (hv.trans (le_abs_self _)).trans_lt hsmall
  obtain ⟨a, ha⟩ := A.finite_toSet.bddBelow
  obtain ⟨b, hb⟩ := A.finite_toSet.bddAbove
  refine ⟨a, b, fun y => ⟨?_, ?_⟩⟩
  · by_contra hy
    obtain ⟨φ, hyzero, haone, hφ⟩ := exists_separating_latticeHom y a hy
    let ψ : Dual L := ⟨fun x => φ x - 1,
      fun x z => by dsimp; rw [map_sup, ← max_sub_sub_right],
      fun x z => by dsimp; rw [map_inf, ← min_sub_sub_right],
      fun x => abs_le.mpr ⟨by linarith [(hφ x).1], by linarith [(hφ x).2]⟩⟩
    have hz (x : L) (hx : x ∈ A) : ψ.val x = 0 := by
      change φ x - 1 = 0
      have hlow : 1 ≤ φ x := haone ▸ OrderHomClass.monotone φ (ha hx)
      exact sub_eq_zero.mpr (le_antisymm (hφ x).2 hlow)
    have hbad := hkill ψ hz y
    change |φ y - 1| < 1 at hbad
    rw [hyzero] at hbad
    norm_num at hbad
  · by_contra hy
    obtain ⟨φ, hbzero, hyone, hφ⟩ := exists_separating_latticeHom b y hy
    let ψ : Dual L := ⟨φ, map_sup φ, map_inf φ,
      fun x => (abs_of_nonneg (hφ x).1).trans_le (hφ x).2⟩
    have hz (x : L) (hx : x ∈ A) : ψ.val x = 0 := by
      change φ x = 0
      apply le_antisymm _ (hφ x).1
      exact (OrderHomClass.monotone φ (hb hx)).trans_eq hbzero
    have hbad := hkill ψ hz y
    change |φ y| < 1 at hbad
    rw [hyone] at hbad
    norm_num at hbad

end FBLOverLattice
