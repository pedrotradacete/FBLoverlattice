import FBLOverLattice.RepresentationCore

/-! # Equality of the quotient and functional free norms -/

noncomputable section
universe u
namespace FBLOverLattice

/-- Equation (2.1): equality of the quotient norm and the functional norm. -/
theorem norm_eq_freeNorm {L : Type u} [Lattice L] [Nonempty L] (f : FBL L) :
    ‖f‖ = freeNorm (repr f) := by sorry

end FBLOverLattice
