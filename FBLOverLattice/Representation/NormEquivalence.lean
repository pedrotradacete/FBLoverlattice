import FBLOverLattice.Representation.NormContinuity

/-! # Equivalence of the quotient and functional free norms

The finite-family norm is contractive for the quotient norm, and the reverse
comparison holds with factor two. No exact identity is asserted for general lattices.
-/

noncomputable section
universe u
namespace FBLOverLattice

/-- A single scalar character is an admissible family, so the uniform norm is
bounded by the finite-family norm. -/
theorem norm_asContinuousFunction_le_freeNorm {L : Type u} [Lattice L] [Nonempty L]
    (f : FBL L) : ‖asContinuousFunction f‖ ≤ freeNorm (repr f) :=
  (ContinuousMap.norm_le _ ENNReal.toReal_nonneg).mpr fun φ => by
    change |repr f φ| ≤ freeNorm (repr f)
    exact (ENNReal.ofReal_le_iff_le_toReal (repr_freeENorm_ne_top f)).mp
      (ofReal_abs_le_freeENorm (repr f) φ)

/-- The quotient norm is at most twice the finite-family norm, without requiring
endpoints in the generating lattice. -/
theorem norm_le_two_freeNorm {L : Type u} [Lattice L] [Nonempty L] (f : FBL L) :
    ‖f‖ ≤ 2 * freeNorm (repr f) :=
  (norm_le_two_norm_asContinuousFunction f).trans
    (mul_le_mul_of_nonneg_left (norm_asContinuousFunction_le_freeNorm f) (by norm_num))

/-- The general quotient and finite-family norms are uniformly equivalent.
This replaces the unrestricted exact norm identity in the function representation. -/
theorem norm_equiv_freeNorm {L : Type u} [Lattice L] [Nonempty L] (f : FBL L) :
    freeNorm (repr f) ≤ ‖f‖ ∧ ‖f‖ ≤ 2 * freeNorm (repr f) :=
  ⟨freeNorm_repr_le_norm f, norm_le_two_freeNorm f⟩

end FBLOverLattice
