import FBLOverLattice.Operators.Basic
import FBLOverLattice.Density.Chains
import FBLOverLattice.Operators.CanonicalImage

/-! # Further constructions and supporting assertions used by the paper -/

noncomputable section
open scoped BigOperators
open TopologicalSpace

universe u v
namespace FBLOverLattice

/-- Introduction and Section 2: the free object on a set has the bounded-map universal property. -/
theorem exists_unique_set_lift {L : Type u} [Nonempty L]
    {X : Type v} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [BanachLattice X] (T : L → X) (hT : IsBoundedMap T) :
    ∃! S : FreeSet L →L[ℝ] X, IsVecLatHom (S : FreeSet L → X) ∧
      (∀ x, S (setGenerator x) = T x) ∧ ‖S‖ = ⨆ x, ‖T x‖ :=
  exists_unique_freeSet_lift T hT

/-- Definition 2.4: the quotient construction has the stated universal property. -/
theorem isFree_delta (L : Type u) [Lattice L] [Nonempty L] :
    IsFree.{u,u,v} (delta : LatticeHom L (FBL L)) :=
  ⟨⟨1, norm_delta_le_one⟩, fun _ _ _ _ _ T hT => exists_unique_lift T hT⟩

/-- Section 2: the closed-ideal quotient map is onto. -/
theorem quotientMap_surjective (L : Type u) [Lattice L] :
    Function.Surjective (quotientMap L) :=
  Submodule.Quotient.mk_surjective (relationIdeal L).toSubmodule

/-- Section 2: reduction of a possibly nondistributive lattice to its canonical image. -/
theorem isometry_to_canonical_image (L : Type u) [Lattice L] [Nonempty L] :
    Nonempty (BanachLatEquiv (FBL L)
      (FBL (imageSublattice (delta : LatticeHom L (FBL L))))) :=
  canonical_image_lattice_isometry L

/-- Section 2: injectivity forces distributivity of the existing lattice operations. -/
theorem distributive_of_delta_injective {L : Type u} [Lattice L]
    (h : Function.Injective (delta : L → FBL L)) :
    ∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  let := AddCommGroup.toDistribLattice (FBL L)
  intro x y z
  apply h
  simp only [map_inf, map_sup, inf_sup_left]

/-- Uniform domination step in the proof of Theorem 3.2: a strong unit uniformly controls the
bounded family of generators. -/
theorem strongUnit_uniform_generator_bound {L : Type u} [DistribLattice L]
    [Nonempty L] (f : FBL L) (hf : StrongOrderUnit f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : L, |delta x| ≤ C • f := by
  obtain ⟨C, hC, hb⟩ := strongOrderUnit_norm_bound f hf
  exact ⟨C, hC, fun x => (hb (delta x)).trans
    (smul_le_smul_of_nonneg_right (mul_le_of_le_one_right hC.le (norm_delta_le_one x)) hf.1)⟩

/-- Free-set density formula recalled in the proof of Theorem 4.1: the density of the free object on
the underlying set. -/
theorem density_FreeSet (L : Type u) [Nonempty L] :
    densityCharacter (FreeSet L) = max Cardinal.aleph0 (Cardinal.mk L) :=
  density_FreeSet_eq L

/-- Projection constructed in the proof of Theorem 4.9: clamping to an interval induces a projection
on the free Banach lattice. -/
def intervalProjection {L : Type u} [DistribLattice L] [Nonempty L]
    (a b : L) (h : a ≤ b) : FBL L →L[ℝ] FBL L :=
  letI : Nonempty (intervalSublattice a b) := intervalNonempty a b h
  (induced (intervalInclusion a b)).comp (induced (intervalRetraction a b h))

/-- Projection identity in the proof of Theorem 4.9: idempotence of the induced interval projection. -/
theorem intervalProjection_idempotent {L : Type u} [DistribLattice L] [Nonempty L]
    (a b : L) (h : a ≤ b) :
    (intervalProjection a b h).comp (intervalProjection a b h) =
      intervalProjection a b h := interval_induced_projection_idempotent a b h

/-- Fixed-point identity in the proof of Theorem 4.9: elements generated inside the interval are
fixed by its projection. -/
theorem intervalProjection_fixes {L : Type u} [DistribLattice L] [Nonempty L]
    (a b : L) (h : a ≤ b) (f : FBL L)
    (hf : f ∈ (VectorSublattice.generated (delta '' Set.Icc a b)).topologicalClosure) :
    intervalProjection a b h f = f := interval_induced_projection_fixes a b h f hf

/-- Strict positivity step in the forward proof of Theorem 6.1: a quasi-interior point is strictly
positive off the zero homomorphism. -/
theorem quasiInteriorPoint_repr_pos {L : Type u} [DistribLattice L] [Nonempty L]
    (u : FBL L) (hu : QuasiInteriorPoint u) (φ : Dual L) (hφ : φ ≠ zeroDual L) :
    0 < repr u φ := quasiInterior_repr_strictly_positive u hu φ hφ

end FBLOverLattice
