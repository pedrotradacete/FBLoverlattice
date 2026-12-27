import FBLOverLattice.Norms.Cube.FreeSet
import FBLOverLattice.Norms.Cube.Radial
import FBLOverLattice.Norms.FiniteEstimates
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Radial cutoffs and norm estimates near the finite lattice-character boundary. -/

noncomputable section
open scoped BigOperators ENNReal
namespace FBLOverLattice

/-- For a nonempty set `S` in a pseudometric space `X`, and `δ > 0`, there is a continuous function
from `X` to `[0, 1]` that is a equal to one on `S`, and vanishing outside an open `δ`-neighborhood. -/
private theorem exists_metric_cutoff {X : Type*} [PseudoMetricSpace X]
    (S : Set X) (hS : S.Nonempty) (δ : ℝ) (hδ : 0 < δ) :
    ∃ e : C(X, ℝ), (∀ x, 0 ≤ e x ∧ e x ≤ 1) ∧
      (∀ x ∈ S, e x = 1) ∧
      ∀ x, 0 < e x → ∃ y ∈ S, dist x y < δ := by
  let e : C(X, ℝ) := ⟨fun x => max 0 (1 - Metric.infDist x S / δ),
    continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt (s := S)).div_const δ))⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · intro x
    exact ⟨le_max_left _ _, max_le zero_le_one (by
      have := div_nonneg (Metric.infDist_nonneg (x := x) (s := S)) hδ.le
      linarith)⟩
  · intro x hx
    simp [e, Metric.infDist_zero_of_mem hx]
  · intro x hx
    have hh : Metric.infDist x S / δ < 1 := by
      change 0 < max 0 (1 - Metric.infDist x S / δ) at hx
      rcases lt_max_iff.mp hx with h | h
      · exact (lt_irrefl _ h).elim
      · linarith
    exact (Metric.infDist_lt_iff hS).mp ((div_lt_iff₀ hδ).mp hh |>.trans_eq (one_mul δ))

/-- Choose a boundary direction for every point in the cube `[-1, 1]^L` for finite `L`. -/
def cubeUnitDirection {L : Type*} [Fintype L] [Nonempty L]
    (ξ : SetCube L) : CubeBoundary L :=
  if hξ : ξ.val = 0 then
    ⟨⟨fun _ => 1, fun _ => by simp⟩, by simp⟩
  else cubeNormalize ξ hξ

/-- Multiplying the chosen unit direction by the radius recovers the original point in the cube,
including at zero. -/
theorem cube_scale_unitDirection {L : Type*} [Fintype L] [Nonempty L]
    (ξ : SetCube L) (x : L) :
    ξ.val x = ‖ξ.val‖ * (cubeUnitDirection ξ).val.val x := by
  by_cases hξ : ξ.val = 0
  · simp [hξ]
  · simpa only [cubeUnitDirection, dite_eq_right hξ] using cubeNormalize_scale ξ hξ x

/-- The part of the cube boundary consisting of lattice homomorphisms. -/
def latticeCubeBoundary (L : Type*) [Fintype L] [Lattice L] : Set (CubeBoundary L) :=
  {ξ | ∃ φ : Dual L, dualInCube φ = ξ.val}

/-- The constant-one lattice homomorphism is a point of the `latticeCubeBoundary`. -/
theorem latticeCubeBoundary_nonempty {L : Type*} [Fintype L] [Lattice L] [Nonempty L] :
    (latticeCubeBoundary L).Nonempty := by
  exact ⟨⟨⟨fun _ => 1, fun _ => by simp⟩, by simp⟩,
    constantDual L 1 (by simp), rfl⟩

/-- The chosen unit direction of a lattice homomorphism is still a lattice homomorphism. -/
theorem unitDirection_dual_mem {L : Type*} [Fintype L] [Lattice L] [Nonempty L]
    (φ : Dual L) : cubeUnitDirection (dualInCube φ) ∈ latticeCubeBoundary L := by
  by_cases hφ : (dualInCube φ).val = 0
  · exact ⟨constantDual L 1 (by simp), by
      rw [cubeUnitDirection, dite_eq_left hφ]
      rfl⟩
  · let r := ‖(dualInCube φ).val‖⁻¹
    have hr : 0 ≤ r := inv_nonneg.mpr (norm_nonneg _)
    refine ⟨⟨(cubeNormalize (dualInCube φ) hφ).val.val, ?_, ?_,
      (cubeNormalize (dualInCube φ) hφ).val.property⟩, ?_⟩
    · intro x y
      change r * φ.val (x ⊔ y) = max (r * φ.val x) (r * φ.val y)
      rw [φ.property.1, mul_max_of_nonneg _ _ hr]
    · intro x y
      change r * φ.val (x ⊓ y) = min (r * φ.val x) (r * φ.val y)
      rw [φ.property.2.1, mul_min_of_nonneg _ _ hr]
    · simp only [cubeUnitDirection, dite_eq_right hφ]
      rfl

/-- For finite `L`, and `f : FBL L`, the modification of an existing homogeneous extension using
a cutoff function so that its free norm on the whole cube is controlled by its free norm on the
lattice homomorphisms. -/
theorem cube_cutoff_norm_bound {L : Type*} [Fintype L] [Lattice L] [Nonempty L]
    (f : FBL L) (F : C(SetCube L, ℝ)) (hF : CubePositivelyHomogeneous F)
    (hagree : ∀ φ : Dual L, F (dualInCube φ) = repr f φ)
    (e : C(CubeBoundary L, ℝ)) (he : ∀ u, 0 ≤ e u ∧ e u ≤ 1)
    (heone : ∀ u ∈ latticeCubeBoundary L, e u = 1)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hnear : ∀ u, 0 < e u → ∃ φ : Dual L,
      (∀ x, |φ.val x - u.val.val x| ≤ δ) ∧
        |F u.val| ≤ |repr f φ| + η) :
    ∃ H : C(SetCube L, ℝ), CubePositivelyHomogeneous H ∧
      (∀ φ : Dual L, H (dualInCube φ) = repr f φ) ∧
      cubeENorm H ≤ ENNReal.ofReal
        ((1 + (Fintype.card L : ℝ) * δ) * freeNorm (repr f) + (Fintype.card L : ℝ) * η) := by
  classical
  let g : C(CubeBoundary L, ℝ) := e * (F.comp ⟨Subtype.val, continuous_subtype_val⟩)
  obtain ⟨H, hH, hHb, _⟩ := exists_cube_radial_extension g
  have hrad (ξ : SetCube L) :
      H ξ = ‖ξ.val‖ * (e (cubeUnitDirection ξ) * F (cubeUnitDirection ξ).val) := by
    exact (hH ‖ξ.val‖ (norm_nonneg _) (cubeUnitDirection ξ).val ξ
      (cube_scale_unitDirection ξ)).trans (congrArg (‖ξ.val‖ * ·) (hHb (cubeUnitDirection ξ)))
  refine ⟨H, hH, ?_, ?_⟩
  · intro φ
    rw [hrad, heone _ (unitDirection_dual_mem φ), one_mul]
    exact (hF ‖(dualInCube φ).val‖ (norm_nonneg _) _ _
      (cube_scale_unitDirection (dualInCube φ))).symm.trans (hagree φ)
  · unfold cubeENorm
    refine iSup_le fun n => iSup_le fun ξ => iSup_le fun hadm => ?_
    let u : Fin n → CubeBoundary L := fun i => cubeUnitDirection (ξ i)
    let r : Fin n → ℝ := fun i => ‖(ξ i).val‖ * e (u i)
    let a : Fin n → ℝ := fun i => F (u i).val
    have hr (i) : 0 ≤ r i := mul_nonneg (norm_nonneg _) (he _).1
    have heval (i) : H (ξ i) = r i * a i := by
      rw [hrad]
      exact (mul_assoc _ _ _).symm
    have hcoord (i) (x) : r i * |(u i).val.val x| ≤ |(ξ i).val x| := by
      calc
        r i * |(u i).val.val x| ≤ ‖(ξ i).val‖ * 1 * |(u i).val.val x| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (he _).2 (norm_nonneg _)) (abs_nonneg _)
        _ = |(ξ i).val x| := by
          rw [cube_scale_unitDirection (ξ i) x, abs_mul, abs_of_nonneg (norm_nonneg _), mul_one]
    have hadm' (x) : ∑ i, r i * |(u i).val.val x| ≤ 1 :=
      (Finset.sum_le_sum fun i _ => hcoord i x).trans (hadm x)
    have hsphere (i) : ∃ x, |(u i).val.val x| = 1 := by
      obtain ⟨x, hx⟩ := (IsGreatest.pi_norm (u i).val.val).1
      exact ⟨x, hx.trans (u i).property⟩
    have hmass := admissible_sphere_weights_le_card (fun i => (u i).val.val) r hr hsphere hadm'
    have hchoice (i) : ∃ φ : Dual L, 0 < r i →
        (∀ x, |φ.val x - (u i).val.val x| ≤ δ) ∧ |a i| ≤ |repr f φ| + η := by
      by_cases hi : 0 < r i
      · have hei : 0 < e (u i) := by
          have ht := norm_nonneg (ξ i).val
          change 0 < ‖(ξ i).val‖ * e (u i) at hi
          nlinarith
        obtain ⟨φ, hφ⟩ := hnear (u i) hei
        exact ⟨φ, fun _ => hφ⟩
      · exact ⟨zeroDual L, fun hi' => (hi hi').elim⟩
    choose φ hφ using hchoice
    have hbound := weighted_family_perturbation_bound (repr f) (repr_homogeneous f)
      (repr_freeENorm_ne_top f) φ (fun i => (u i).val.val) a r hr hδ hη hmass hadm'
      (fun i hi => (hφ i hi).1) (fun i hi => (hφ i hi).2)
    have habs (i) : |H (ξ i)| = r i * |a i| := by
      rw [heval, abs_mul, abs_of_nonneg (hr i)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (H (ξ i)))]
    exact ENNReal.ofReal_le_ofReal ((Finset.sum_congr rfl (fun i _ => habs i)).le.trans hbound)

/-- Fof finite `L`, existence of an extension from the lattice dual to the entire cube with
arbitrarily small increase in the free norm. -/
theorem exists_cube_extension_perturbed {L : Type*} [Fintype L] [Lattice L] [Nonempty L]
    (f : FBL L) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ H : C(SetCube L, ℝ), CubePositivelyHomogeneous H ∧
      (∀ φ : Dual L, H (dualInCube φ) = repr f φ) ∧
      cubeENorm H ≤ ENNReal.ofReal
        ((1 + (Fintype.card L : ℝ) * δ) * freeNorm (repr f) + (Fintype.card L : ℝ) * η) := by
  obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective (relationIdeal L).toSubmodule f
  change quotientMap L g = f at hg
  let F := freeSetCubeMap g
  have hF : CubePositivelyHomogeneous F := by
    intro r hr ξ ζ h
    simpa only [F, freeSetCubeMap_apply] using setRepr_homogeneous g r hr ξ ζ h
  have hagree (φ : Dual L) : F (dualInCube φ) = repr f φ := by
    simpa only [F, freeSetCubeMap_apply] using
      (repr_quotientMap_eq_setRepr g φ).symm.trans (congrArg (fun f => repr f φ) hg)
  let FB : C(CubeBoundary L, ℝ) := F.comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨τ, hτ, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous FB.continuous) η hη
  obtain ⟨e, he, heone, henear⟩ := exists_metric_cutoff (latticeCubeBoundary L)
    latticeCubeBoundary_nonempty (min δ τ) (lt_min hδ hτ)
  apply cube_cutoff_norm_bound f F hF hagree e he heone hδ.le hη.le
  intro u hu
  obtain ⟨v, hv, huv⟩ := henear u hu
  obtain ⟨φ, hφ⟩ := hv
  refine ⟨φ, ?_, ?_⟩
  · intro x
    have hd : dist u.val.val v.val.val ≤ δ := huv.le.trans (min_le_left _ _)
    have hx := (dist_pi_le_iff hδ.le).mp hd x
    have hφx : φ.val x = v.val.val x := congrArg (fun ξ : SetCube L => ξ.val x) hφ
    rw [hφx, ← Real.dist_eq, dist_comm]
    exact hx
  · have hd : |F u.val - F v.val| < η := by
      exact hcont (huv.trans_le (min_le_right _ _))
    have hvF : F v.val = repr f φ := (congrArg F hφ).symm.trans (hagree φ)
    calc
      |F u.val| = |F v.val + (F u.val - F v.val)| := by congr 1; ring
      _ ≤ |F v.val| + |F u.val - F v.val| := abs_add_le _ _
      _ ≤ |repr f φ| + η := add_le_add (congrArg abs hvF).le hd.le

end FBLOverLattice
