import FBLOverLattice.Norms.Cube.FreeSet
import FBLOverLattice.Representation.NormContinuity
import FBLOverLattice.Norms.Cube.Cutoff

/-! The exact quotient and finite-family norm identity for finite lattices. -/

noncomputable section

open scoped ENNReal

namespace FBLOverLattice

/-- Existence of approximately norm-preserving extensions to the entire cube implies the exact
norm identity for finite lattices. -/
theorem norm_eq_freeNorm_of_cube_approximations {L : Type*}
    [Fintype L] [Lattice L] [Nonempty L] (f : FBL L)
    (h : ∀ (δ η : ℝ), 0 < δ → 0 < η →
      ∃ H : C(SetCube L, ℝ), CubePositivelyHomogeneous H ∧
        (∀ φ : Dual L, H (dualInCube φ) = repr f φ) ∧
        cubeENorm H ≤ ENNReal.ofReal
          ((1 + Fintype.card L * δ) * freeNorm (repr f) + Fintype.card L * η)) :
    ‖f‖ = freeNorm (repr f) := by
  apply le_antisymm _ (freeNorm_repr_le_norm f)
  apply le_of_forall_pos_le_add
  intro ε hε
  let C := freeNorm (repr f)
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hN : 0 < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let d := ε / (Fintype.card L * (C + 1))
  have hd : 0 < d := div_pos hε (mul_pos hN (by linarith))
  obtain ⟨H, hH, hHeq, hHnorm⟩ := h d d hd hd
  have hbound := norm_le_of_cube_extension f H hH hHeq
    (show 0 ≤ (1 + Fintype.card L * d) * freeNorm (repr f) + Fintype.card L * d by
      change 0 ≤ (1 + Fintype.card L * d) * C + Fintype.card L * d
      positivity) hHnorm
  have heq : (1 + Fintype.card L * d) * C + Fintype.card L * d = C + ε := by
    dsimp [d]
    field_simp
    nlinarith
  exact hbound.trans_eq heq

/-- The quotient free norm is the admissible-family norm when the generating lattice is finite. -/
theorem norm_eq_freeNorm_finite {L : Type*} [Fintype L] [Lattice L] [Nonempty L]
    (f : FBL L) : ‖f‖ = freeNorm (repr f) :=
  norm_eq_freeNorm_of_cube_approximations f (exists_cube_extension_perturbed f)

end FBLOverLattice
