import FBLOverLattice.Representation.Core
import BanLat.FunctionalCalculus

/-! # The finite coordinate cube and its positively homogeneous norm -/

noncomputable section
open scoped BigOperators ENNReal
namespace FBLOverLattice

/-- The bounded scalar maps on a set, without lattice relations. -/
abbrev SetCube (L : Type*) := {ξ : L → ℝ // ∀ x, |ξ x| ≤ 1}

/-- The coordinate cube is compact by compactness of the product of closed unit intervals. -/
instance setCubeCompactSpace (L : Type*) : CompactSpace (SetCube L) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact {ξ : L → ℝ | ∀ x, |ξ x| ≤ 1}
  simpa only [abs_le, Set.mem_Icc] using
    isCompact_pi_infinite (fun _ : L => isCompact_Icc (a := (-1 : ℝ)) (b := 1))

/-- Positive homogeneity on the coordinate cube. -/
def CubePositivelyHomogeneous {L : Type*} (f : SetCube L → ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∀ ξ η : SetCube L,
    (∀ x, η.val x = r * ξ.val x) → f η = r * f ξ

/-- Admissibility of a finite family in the free norm on the cube. -/
def CubeAdmissible {L : Type*} {n : ℕ} (ξ : Fin n → SetCube L) : Prop :=
  ∀ x : L, ∑ i, |(ξ i).val x| ≤ 1

/-- The extended free norm on unrestricted bounded scalar maps. -/
def cubeENorm {L : Type*} (f : SetCube L → ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (ξ : Fin n → SetCube L) (_ : CubeAdmissible ξ),
    ∑ i, ENNReal.ofReal |f (ξ i)|

/-- The real free norm on the cube, used for functions of finite extended norm. -/
def cubeNorm {L : Type*} (f : SetCube L → ℝ) : ℝ := (cubeENorm f).toReal

/-- The pointwise dual includes into the cube by forgetting lattice preservation. -/
def dualInCube {L : Type*} [Lattice L] (φ : Dual L) : SetCube L :=
  ⟨φ.val, φ.property.2.2⟩

/-- Viewing a bounded lattice character as a cube point is continuous in the product topology. -/
theorem continuous_dualInCube {L : Type*} [Lattice L] :
    Continuous (dualInCube (L := L)) := continuous_subtype_val.subtype_mk _

/-- The boundary of the finite cube for its supremum norm. -/
abbrev CubeBoundary (L : Type*) [Fintype L] := {ξ : SetCube L // ‖ξ.val‖ = 1}

/-- In finitely many coordinates, the norm-one boundary is a closed subset of the compact cube. -/
instance cubeBoundaryCompactSpace (L : Type*) [Fintype L] : CompactSpace (CubeBoundary L) :=
  isCompact_iff_compactSpace.mp ((isClosed_eq (continuous_norm.comp continuous_subtype_val)
    continuous_const).isCompact)

end FBLOverLattice
