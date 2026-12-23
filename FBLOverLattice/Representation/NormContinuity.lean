import FBLOverLattice.Representation.Core

/-! Lipschitz continuity of the free norm as supremum of sums of evaluations over admissible families
and transfer of exact identities from FVL. -/

noncomputable section

open scoped ENNReal

namespace FBLOverLattice

variable {L : Type*} [Lattice L] [Nonempty L]

/-- For every `f : FBL L`, the free norm of its functional representation as supremum of sums of
evaluations over admissible families is bounded by its quotient free norm. -/
theorem freeNorm_repr_le_norm (f : FBL L) : freeNorm (repr f) ≤ ‖f‖ := by
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (repr_freeENorm_le f)

/-- The free norm as supremum of sums of evaluations over admissible families satisfies the triangle
inequality. -/
theorem freeNorm_repr_add_le (f g : FBL L) :
    freeNorm (repr (f + g)) ≤ freeNorm (repr f) + freeNorm (repr g) := by
  have heq : repr (f + g) = repr f + repr g := funext (repr_add f g)
  unfold freeNorm
  rw [heq]
  exact (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨repr_freeENorm_ne_top f, repr_freeENorm_ne_top g⟩)
    (freeENorm_add_le _ _)).trans ENNReal.toReal_add_le

/-- The free norm as supremum of sums of evaluations over admissible families of two represented
elements differ by at most their free quotient-norm distance. -/
theorem freeNorm_repr_le_add (f g : FBL L) :
    freeNorm (repr f) ≤ freeNorm (repr g) + ‖f - g‖ := by
  calc
    freeNorm (repr f) = freeNorm (repr (g + (f - g))) := by congr 2; abel
    _ ≤ freeNorm (repr g) + freeNorm (repr (f - g)) := freeNorm_repr_add_le _ _
    _ ≤ freeNorm (repr g) + ‖f - g‖ := by gcongr; exact freeNorm_repr_le_norm _

/-- The free norm as supremum of sums of evaluations over admissible families, viewed as a real-valued
function on `FBL L`, is 1-Lipschitz. -/
theorem freeNorm_repr_lipschitz : LipschitzWith 1 (fun f : FBL L => freeNorm (repr f)) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply abs_le.mpr
  constructor
  · have h := freeNorm_repr_le_add g f
    rw [norm_sub_rev] at h
    linarith
  · linarith [freeNorm_repr_le_add f g]

/-- If the free norm is bounded by the quotient free norm on the dense sublattice containing the
generators, then the two norms are equal. -/
theorem norm_eq_freeNorm_of_FVL
    (h : ∀ f : FBL L, f ∈ FVL L → ‖f‖ ≤ freeNorm (repr f))
    (f : FBL L) : ‖f‖ = freeNorm (repr f) := by
  apply le_antisymm _ (freeNorm_repr_le_norm f)
  have hc : IsClosed {g : FBL L | ‖g‖ ≤ freeNorm (repr g)} :=
    isClosed_le continuous_norm freeNorm_repr_lipschitz.continuous
  exact closure_minimal (fun g hg => h g hg) hc (dense_FVL L f)

end FBLOverLattice
