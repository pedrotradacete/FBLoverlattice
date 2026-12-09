import FBLOverLattice.Norms.FiniteRetractions

/-! Exact norm identities on chains via finite clamping retractions. -/

noncomputable section

namespace FBLOverLattice

/-- Rounding down to a finite subset, with its minimum as the lower endpoint,
produces a finite-range lattice retraction on a chain. -/
theorem linearOrder_finite_retractions (L : Type*) [LinearOrder L] [Nonempty L] :
    FiniteLatticeRetractions L := by
  classical
  intro n x
  let s : Finset L := insert (Classical.arbitrary L) (Finset.univ.image x)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  let a : L := s.min' hs
  let q : L → L := fun y => s.sup' hs (fun b => if b ≤ y then b else a)
  have hmono : Monotone q := by
    intro y z hyz
    apply Finset.sup'_le
    intro b hb
    have hstep : (if b ≤ y then b else a) ≤ (if b ≤ z then b else a) := by
      by_cases hby : b ≤ y
      · simp [hby, hby.trans hyz]
      · by_cases hbz : b ≤ z
        · simpa [hby, hbz, a] using s.min'_le b hb
        · simp [hby, hbz]
    exact hstep.trans (Finset.le_sup' (fun b => if b ≤ z then b else a) hb)
  let r : LatticeHom L L := {
    toFun := q
    map_sup' := hmono.map_sup
    map_inf' := hmono.map_inf }
  have hmem (y : L) : q y ∈ s := by
    obtain ⟨b, hb, heq⟩ := Finset.exists_mem_eq_sup' hs (fun b => if b ≤ y then b else a)
    change s.sup' hs (fun b => if b ≤ y then b else a) ∈ s
    rw [heq]
    split_ifs
    · exact hb
    · exact s.min'_mem hs
  have hfix (y : L) (hy : y ∈ s) : q y = y := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro b hb
      split_ifs with hby
      · exact hby
      · exact s.min'_le y hy
    · have hle := Finset.le_sup' (fun b => if b ≤ y then b else a) hy
      simpa only [le_refl, ite_true] using hle
  refine ⟨r, s.finite_toSet.subset ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact hmem y
  · intro i
    apply hfix
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- The admissible-family norm formula holds for every linearly ordered generating lattice. -/
theorem norm_eq_freeNorm_chain {L : Type*} [LinearOrder L] [Nonempty L] (f : FBL L) :
    ‖f‖ = freeNorm (repr f) :=
  norm_eq_freeNorm_of_finite_retractions (linearOrder_finite_retractions L) f

end FBLOverLattice
