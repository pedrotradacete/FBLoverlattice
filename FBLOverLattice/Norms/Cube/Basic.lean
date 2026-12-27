import FBLOverLattice.Representation.Core
import BanLat.FunctionalCalculus

/-! # The finite coordinate cube and its positively homogeneous norm -/

noncomputable section
open scoped BigOperators ENNReal
namespace FBLOverLattice

/-- The maps from `L` to `[-1, 1]`. -/
abbrev SetCube (L : Type*) := {ξ : L → ℝ // ∀ x, |ξ x| ≤ 1}

/-- The set `[-1,1]^L` is compact with the product topology. -/
instance setCubeCompactSpace (L : Type*) : CompactSpace (SetCube L) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact {ξ : L → ℝ | ∀ x, |ξ x| ≤ 1}
  simpa only [abs_le, Set.mem_Icc] using
    isCompact_pi_infinite (fun _ : L => isCompact_Icc (a := (-1 : ℝ)) (b := 1))

/-- A map `f:[-1,1]^L → ℝ` is positively homogeneous if `f (r * ξ) = r * f ξ` for all `r ≥ 0` and `ξ`. -/
def CubePositivelyHomogeneous {L : Type*} (f : SetCube L → ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∀ ξ η : SetCube L,
    (∀ x, η.val x = r * ξ.val x) → f η = r * f ξ

/-- Admissibility of a finite family in the free norm on `[-1,1]^L`. -/
def CubeAdmissible {L : Type*} {n : ℕ} (ξ : Fin n → SetCube L) : Prop :=
  ∀ x : L, ∑ i, |(ξ i).val x| ≤ 1

/-- The extended free norm on unrestricted bounded scalar maps as supremum over sums of absolute
values of the function values on admissible families. -/
def cubeENorm {L : Type*} (f : SetCube L → ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (ξ : Fin n → SetCube L) (_ : CubeAdmissible ξ),
    ∑ i, ENNReal.ofReal |f (ξ i)|

/-- The real free norm on the cube, used for functions of finite extended norm, as supremum over sums of absolute
values of the function values on admissible families. -/
def cubeNorm {L : Type*} (f : SetCube L → ℝ) : ℝ := (cubeENorm f).toReal

/-- The elements of `Dual L` belong to the cube `[−1, 1]^L`. -/
def dualInCube {L : Type*} [Lattice L] (φ : Dual L) : SetCube L :=
  ⟨φ.val, φ.property.2.2⟩

/-- Viewing an element of `Dual L` as a point in `[-1, 1]^L` is continuous in the product topology. -/
theorem continuous_dualInCube {L : Type*} [Lattice L] :
    Continuous (dualInCube (L := L)) := continuous_subtype_val.subtype_mk _

/-- The boundary of the finite cube `[-1,1]^L` of elements with supremum norm 1. -/
abbrev CubeBoundary (L : Type*) [Fintype L] := {ξ : SetCube L // ‖ξ.val‖ = 1}

/-- In finitely many coordinates, the norm-one boundary is a closed subset of the compact cube. -/
instance cubeBoundaryCompactSpace (L : Type*) [Fintype L] : CompactSpace (CubeBoundary L) :=
  isCompact_iff_compactSpace.mp ((isClosed_eq (continuous_norm.comp continuous_subtype_val)
    continuous_const).isCompact)

end FBLOverLattice
