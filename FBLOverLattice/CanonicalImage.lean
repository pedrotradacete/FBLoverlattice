import FBLOverLattice.Operators
import FBLOverLattice.CanonicalImageCore

/-! # The canonical image and the interval retraction at the level of free lattices -/

noncomputable section
namespace FBLOverLattice

theorem canonical_image_lattice_isometry (L : Type*) [Lattice L] [Nonempty L] :
    Nonempty (BanachLatEquiv (FBL L)
      (FBL (imageSublattice (delta : LatticeHom L (FBL L))))) :=
  ⟨(exists_canonical_range_equivalence L).choose⟩

theorem interval_induced_projection_idempotent {L : Type*} [DistribLattice L] [Nonempty L]
    (a b : L) (h : a ≤ b) :
    letI : Nonempty (intervalSublattice a b) := intervalNonempty a b h
    let P := (induced (intervalInclusion a b)).comp (induced (intervalRetraction a b h))
    P.comp P = P := by
  let : Nonempty (intervalSublattice a b) := intervalNonempty a b h
  have hinv : (induced (intervalRetraction a b h)).comp (induced (intervalInclusion a b)) =
      ContinuousLinearMap.id ℝ (FBL (intervalSublattice a b)) := by
    rw [← induced_comp, interval_retract, induced_id]
  apply DFunLike.ext
  intro f
  exact congrArg (induced (intervalInclusion a b))
    (DFunLike.congr_fun hinv (induced (intervalRetraction a b h) f))

theorem interval_induced_projection_fixes {L : Type*} [DistribLattice L] [Nonempty L]
    (a b : L) (h : a ≤ b) (f : FBL L)
    (hf : f ∈ (VectorSublattice.generated (delta '' Set.Icc a b)).topologicalClosure) :
    letI : Nonempty (intervalSublattice a b) := intervalNonempty a b h
    (induced (intervalInclusion a b)) ((induced (intervalRetraction a b h)) f) = f := by
  let : Nonempty (intervalSublattice a b) := intervalNonempty a b h
  let P := (induced (intervalInclusion a b)).comp (induced (intervalRetraction a b h))
  have hP : IsVecLatHom (P : FBL L → FBL L) := continuousLinearMap_comp_isVecLatHom _ _
    (induced_isVecLatHom _) (induced_isVecLatHom _)
  let S : VectorSublattice (FBL L) := {
    toSubmodule := P.toLinearMap.eqLocus (LinearMap.id : FBL L →ₗ[ℝ] FBL L)
    sup_mem' := fun hx hy => by
      change P _ = _ at hx hy
      change P (_ ⊔ _) = _ ⊔ _
      rw [hP.map_sup', hx, hy]
      rfl }
  have hclosed : IsClosed (S : Set (FBL L)) := isClosed_eq P.continuous continuous_id
  have hgen : (VectorSublattice.generated (delta '' Set.Icc a b) : Set (FBL L)) ⊆ S := by
    apply VectorSublattice.generated_le
    rintro _ ⟨x, hx, rfl⟩
    change induced (intervalInclusion a b) (induced (intervalRetraction a b h) (delta x)) = delta x
    rw [induced_delta, induced_delta]
    change delta (a ⊔ (x ⊓ b)) = delta x
    rw [inf_eq_left.mpr hx.2, sup_eq_right.mpr hx.1]
  exact closure_minimal hgen hclosed hf

end FBLOverLattice
