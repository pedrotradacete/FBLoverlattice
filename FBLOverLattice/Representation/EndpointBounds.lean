import FBLOverLattice.Representation.NormEquivalence

/-! # Evaluation bounds for lattices with endpoints -/

noncomputable section
namespace FBLOverLattice

/-- Scalar evaluation of `repr f` preserves the vector lattice modulus. -/
@[simp] theorem repr_abs {L : Type*} [Lattice L] [Nonempty L] (f : FBL L) (φ : Dual L) :
    repr |f| φ = |repr f φ| :=
  (VecLatHom.ofIsVecLatHom _ (repr_isVecLatHom φ)).map_abs f

/-- Every `repr f` vanishes at the zero character by positive homogeneity. -/
theorem repr_zeroDual {L : Type*} [Lattice L] [Nonempty L] (f : FBL L) :
    repr f (zeroDual L) = 0 := by
  have h := repr_homogeneous f 0 le_rfl (zeroDual L) (zeroDual L)
    (fun x => by simp [zeroDual])
  simpa only [zero_mul] using h

/-- When `a` and `b` are respectively the minimum and maximum of the lattice `L`, evaluation of
elements of `Dual L` at `a` and `b` gives the minimum and maximum of the evaluation of any `f : FBL L`. -/
theorem abs_repr_le_norm_mul_endpoints {L : Type*} [Lattice L] [Nonempty L]
    (a b : L) (ha : ∀ x, a ≤ x) (hb : ∀ x, x ≤ b)
    (f : FBL L) (φ : Dual L) :
    |repr f φ| ≤ ‖f‖ * max |φ.val a| |φ.val b| := by
  let t := max |φ.val a| |φ.val b|
  have ht : 0 ≤ t := (abs_nonneg _).trans (le_max_left _ _)
  have hφ (x : L) : |φ.val x| ≤ t :=
    abs_le_max_abs_abs (OrderHomClass.monotone (dualHom φ) (ha x))
      (OrderHomClass.monotone (dualHom φ) (hb x))
  rcases eq_or_lt_of_le ht with hz | htpos
  · have heq : φ = zeroDual L := by
      apply Subtype.ext
      funext x
      have hx := hφ x
      rw [← hz] at hx
      exact abs_eq_zero.mp (le_antisymm hx (abs_nonneg _))
    rw [heq, repr_zeroDual]
    simp [zeroDual]
  · let ψ : Dual L := ⟨fun x => φ.val x / t,
      fun x y => (congrArg (fun s : ℝ => s / t) (φ.property.1 x y)).trans
        (max_div_div_right ht _ _).symm,
      fun x y => (congrArg (fun s : ℝ => s / t) (φ.property.2.1 x y)).trans
        (min_div_div_right ht _ _).symm,
      fun x => by
        rw [abs_div, abs_of_nonneg ht]
        exact (div_le_one htpos).mpr (hφ x)⟩
    have hhom : repr f φ = t * repr f ψ :=
      repr_homogeneous f t ht ψ φ (fun x => (mul_div_cancel₀ (φ.val x) htpos.ne').symm)
    rw [hhom, abs_mul, abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left (abs_repr_le_norm f ψ) ht).trans_eq (mul_comm t ‖f‖)

end FBLOverLattice
