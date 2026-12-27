import FBLOverLattice.Norms.Cube.Basic

/-! # Radial extension from the finite cube boundary -/

noncomputable section
namespace FBLOverLattice

/-- Reindexing a finite tuple preserves its supremum norm. -/
private theorem norm_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (v : J → ℝ) : ‖fun i => v (e i)‖ = ‖v‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => norm_le_pi_norm v (e i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (fun i => v (e i)))).mpr
    intro j
    simpa only [Equiv.apply_symm_apply] using norm_le_pi_norm (fun i => v (e i)) (e.symm j)

/-- Normalize a nonzero point of the finite cube `[-1, 1] ^ L` to its supremum-norm unit boundary. -/
def cubeNormalize {L : Type*} [Fintype L] (ξ : SetCube L) (hξ : ξ.val ≠ 0) : CubeBoundary L := by
  let y : L → ℝ := ‖ξ.val‖⁻¹ • ξ.val
  have hy : ‖y‖ = 1 := by
    dsimp [y]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  exact ⟨⟨y, fun x => by
    change ‖y x‖ ≤ 1
    exact (norm_le_pi_norm y x).trans_eq hy⟩, hy⟩

/-- Every nonzero point in the finite cube `[-1, 1] ^ L` is its normalized boundary point multiplied by its norm. -/
theorem cubeNormalize_scale {L : Type*} [Fintype L] (ξ : SetCube L) (hξ : ξ.val ≠ 0) (x : L) :
    ξ.val x = ‖ξ.val‖ * (cubeNormalize ξ hξ).val.val x := by
  change ξ.val x = ‖ξ.val‖ * (‖ξ.val‖⁻¹ * ξ.val x)
  rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hξ)]

/-- Extend a continuous function on the finite cube boundary to a continuous positively homogeneous
function on the finite cube by multiplying its radial value by the radius. -/
theorem exists_cube_radial_extension {L : Type*} [Fintype L]
    (g : C(CubeBoundary L, ℝ)) :
    ∃ F : C(SetCube L, ℝ), CubePositivelyHomogeneous F ∧
      (∀ ξ : CubeBoundary L, F ξ.val = g ξ) ∧
      ∀ (ξ : SetCube L) (hξ : ξ.val ≠ 0),
        F ξ = ‖ξ.val‖ * g (cubeNormalize ξ hξ) := by
  let n := Fintype.card L
  let e : L ≃ Fin n := Fintype.equivFin L
  have hsphere (y : PosHomFunction.ellInfinityUnitSphere n) : ‖y.val‖ = 1 := by
    have h := y.property
    change dist y.val 0 = 1 at h
    simpa only [dist_zero_right] using h
  let E : C(PosHomFunction.ellInfinityUnitSphere n, CubeBoundary L) := {
    toFun := fun y => ⟨⟨fun x => y.val (e x), fun x => by
      change ‖y.val (e x)‖ ≤ 1
      exact (norm_le_pi_norm y.val (e x)).trans_eq (hsphere y)⟩,
      (norm_reindex e y.val).trans (hsphere y)⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact continuous_pi fun x => (continuous_apply (e x)).comp continuous_subtype_val }
  let H := PosHomFunction.extend (g.comp E)
  let F : C(SetCube L, ℝ) := {
    toFun := fun ξ => H (fun i => ξ.val (e.symm i))
    continuous_toFun := H.val.continuous.comp
      (continuous_pi fun i => (continuous_apply (e.symm i)).comp continuous_subtype_val) }
  have hhom : CubePositivelyHomogeneous F := by
    intro r hr ξ η h
    change H (fun i => η.val (e.symm i)) = r * H (fun i => ξ.val (e.symm i))
    have heq : (fun i => η.val (e.symm i)) = r • (fun i => ξ.val (e.symm i)) :=
      funext fun i => h (e.symm i)
    rw [heq]
    exact PosHomFunction.map_smul_of_nonneg H r hr _
  have hagree (ξ : CubeBoundary L) : F ξ.val = g ξ := by
    let y : PosHomFunction.ellInfinityUnitSphere n := ⟨fun i => ξ.val.val (e.symm i), by
      change dist (fun i => ξ.val.val (e.symm i)) 0 = 1
      rw [dist_zero_right, norm_reindex e.symm]
      exact ξ.property⟩
    have hE : E y = ξ := by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      exact congrArg ξ.val.val (e.symm_apply_apply x)
    have h := congrArg (fun f : C(PosHomFunction.ellInfinityUnitSphere n, ℝ) => f y)
      (PosHomFunction.restrict_extend (g.comp E))
    change F ξ.val = g (E y) at h
    simpa only [hE] using h
  refine ⟨F, hhom, hagree, fun ξ hξ => ?_⟩
  exact (hhom ‖ξ.val‖ (norm_nonneg _) (cubeNormalize ξ hξ).val ξ
    (cubeNormalize_scale ξ hξ)).trans (congrArg (‖ξ.val‖ * ·) (hagree (cubeNormalize ξ hξ)))

end FBLOverLattice
