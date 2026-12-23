import FBLOverLattice.Representation.NormContinuity

/-! # Equivalence of the quotient and functional free norms

The free norm as supremum of sums of evaluations over admissible families is contractive for the
quotient norm, and the reverse comparison holds with factor two. -/

noncomputable section
universe u
namespace FBLOverLattice

/-- The uniform norm is bounded by the free norm as supremum of sums of evaluations over admissible families. -/
theorem norm_asContinuousFunction_le_freeNorm {L : Type u} [Lattice L] [Nonempty L]
    (f : FBL L) : ‖asContinuousFunction f‖ ≤ freeNorm (repr f) :=
  (ContinuousMap.norm_le _ ENNReal.toReal_nonneg).mpr fun φ => by
    change |repr f φ| ≤ freeNorm (repr f)
    exact (ENNReal.ofReal_le_iff_le_toReal (repr_freeENorm_ne_top f)).mp
      (ofReal_abs_le_freeENorm (repr f) φ)

/-- The quotient free norm is at most twice the free norm as supremum of sums of evaluations over
admissible families. -/
theorem norm_le_two_freeNorm {L : Type u} [Lattice L] [Nonempty L] (f : FBL L) :
    ‖f‖ ≤ 2 * freeNorm (repr f) :=
  (norm_le_two_norm_asContinuousFunction f).trans
    (mul_le_mul_of_nonneg_left (norm_asContinuousFunction_le_freeNorm f) (by norm_num))

/-- The quotient free norm and the free norm as supremum of sums of evaluations over admissible
families are uniformly equivalent. -/
theorem norm_equiv_freeNorm {L : Type u} [Lattice L] [Nonempty L] (f : FBL L) :
    freeNorm (repr f) ≤ ‖f‖ ∧ ‖f‖ ≤ 2 * freeNorm (repr f) :=
  ⟨freeNorm_repr_le_norm f, norm_le_two_freeNorm f⟩

end FBLOverLattice
