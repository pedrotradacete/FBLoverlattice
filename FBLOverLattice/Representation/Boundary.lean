import FBLOverLattice.Representation.FunctionModel
import FBLOverLattice.Representation.EndpointBounds

/-! # Canonical representation on the normalized endpoint boundary -/

noncomputable section
namespace FBLOverLattice

/-- If `a` and `b` are the minimum and maximum of the lattice `L`, restriction to elements of
`Dual L` normalized at those endpoints identifies the free lattice with all continuous functions
on this boundary. The equivalence preserves the vector lattice operations and is bounded in both
directions. -/
theorem endpoint_boundary_representation {L : Type*} [DistribLattice L] [Nonempty L]
    (a b : L) [CompactSpace {φ : Dual L // max |φ.val a| |φ.val b| = 1}]
    (ha : ∀ x, a ≤ x) (hb : ∀ x, x ≤ b) :
    ∃ e : FBL L ≃L[ℝ] C({φ : Dual L // max |φ.val a| |φ.val b| = 1}, ℝ),
      IsVecLatHom (e : FBL L → C({φ : Dual L // max |φ.val a| |φ.val b| = 1}, ℝ)) ∧
      ∀ f φ, e f φ = repr f φ.val := by
  let K := {φ : Dual L // max |φ.val a| |φ.val b| = 1}
  let V : VecLatHom (FBL L) C(K, ℝ) :=
    { toFun := fun f => (asContinuousFunction f).comp ⟨Subtype.val, continuous_subtype_val⟩
      map_add' := fun f g => ContinuousMap.ext fun φ => repr_add f g φ.val
      map_smul' := fun r f => ContinuousMap.ext fun φ => repr_smul r f φ.val
      map_sup' := fun f g => ContinuousMap.ext fun φ => repr_sup f g φ.val
      map_inf' := fun f g => ContinuousMap.ext fun φ => repr_inf f g φ.val }
  let R := V.toContinuousLinearMap
  have hnorm (f : FBL L) : ‖asContinuousFunction f‖ ≤ ‖R f‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro φ
    change |repr f φ| ≤ ‖R f‖
    let t := max |φ.val a| |φ.val b|
    have ht : 0 ≤ t := (abs_nonneg _).trans (le_max_left _ _)
    have ht1 : t ≤ 1 := max_le (φ.property.2.2 a) (φ.property.2.2 b)
    have hφ (x : L) : |φ.val x| ≤ t :=
      abs_le_max_abs_abs (OrderHomClass.monotone (dualHom φ) (ha x))
        (OrderHomClass.monotone (dualHom φ) (hb x))
    by_cases hz : t = 0
    · have heq : φ = zeroDual L := by
        apply Subtype.ext
        funext x
        change φ.val x = 0
        apply abs_eq_zero.mp
        exact le_antisymm (by simpa only [hz] using hφ x) (abs_nonneg _)
      rw [heq, repr_zeroDual, abs_zero]
      exact norm_nonneg _
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
      let ψ : Dual L := ⟨fun x => φ.val x / t,
        fun x y => (congrArg (fun s : ℝ => s / t) (φ.property.1 x y)).trans
          (max_div_div_right ht _ _).symm,
        fun x y => (congrArg (fun s : ℝ => s / t) (φ.property.2.1 x y)).trans
          (min_div_div_right ht _ _).symm,
        fun x => by
          rw [abs_div, abs_of_nonneg ht]
          exact (div_le_one htpos).mpr (hφ x)⟩
      have hψ : max |ψ.val a| |ψ.val b| = 1 := by
        change max |φ.val a / t| |φ.val b / t| = 1
        rw [abs_div, abs_div, abs_of_nonneg ht, max_div_div_right ht]
        exact div_self hz
      have hhom : repr f φ = t * repr f ψ :=
        repr_homogeneous f t ht ψ φ (fun x => (mul_div_cancel₀ (φ.val x) hz).symm)
      have hbound : |repr f ψ| ≤ ‖R f‖ := by
        change ‖R f ⟨ψ, hψ⟩‖ ≤ ‖R f‖
        exact ContinuousMap.norm_coe_le_norm (R f) ⟨ψ, hψ⟩
      rw [hhom, abs_mul, abs_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left hbound ht).trans
        ((mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)).trans_eq (one_mul _))
  have hanti : AntilipschitzWith 2 R :=
    R.antilipschitz_of_bound fun f => (norm_le_two_norm_asContinuousFunction f).trans
      (mul_le_mul_of_nonneg_left (hnorm f) (by norm_num))
  let u : FBL L := |delta a| ⊔ |delta b|
  have hu (φ : K) : repr u φ.val = 1 := by
    simp only [u, repr_sup, repr_abs, repr_delta]
    exact φ.property
  have hpair (f : C(K, ℝ)) (φ ψ : K) : ∃ g : FBL L, R g φ = f φ ∧ R g ψ = f ψ := by
    classical
    by_cases heq : φ = ψ
    · subst ψ
      refine ⟨f φ • u, ?_, ?_⟩ <;> change repr (f φ • u) φ.val = f φ <;> simp [hu]
    · have hval : φ.val.val ≠ ψ.val.val := fun h => heq (Subtype.ext (Subtype.ext h))
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hval
      have hd : φ.val.val x - ψ.val.val x ≠ 0 := sub_ne_zero.mpr hx
      let z := (φ.val.val x - ψ.val.val x)⁻¹ • (delta x - ψ.val.val x • u)
      have hzφ : repr z φ.val = 1 := by simp [z, repr_delta, hu, hd]
      have hzψ : repr z ψ.val = 0 := by simp [z, repr_delta, hu]
      refine ⟨(f φ - f ψ) • z + f ψ • u, ?_, ?_⟩
      · change repr ((f φ - f ψ) • z + f ψ • u) φ.val = f φ
        simp [hzφ, hu]
      · change repr ((f φ - f ψ) • z + f ψ • u) ψ.val = f ψ
        simp [hzψ, hu]
  have hsurj : Function.Surjective R := by
    intro f
    have hmem : f ∈ closure (Set.range R) := by
      refine mem_closure_of_pairwise_interpolation (Set.range R) ⟨R 0, 0, rfl⟩
        (fun _ hg _ hk => V.range.inf_mem hg hk) (fun _ hg _ hk => V.range.sup_mem hg hk) f ?_
      intro φ ψ
      obtain ⟨g, hgφ, hgψ⟩ := hpair f φ ψ
      exact ⟨R g, ⟨g, rfl⟩, hgφ, hgψ⟩
    rwa [(hanti.isClosed_range R.uniformContinuous).closure_eq] at hmem
  let e := ContinuousLinearEquiv.ofBijective R
    (LinearMap.ker_eq_bot.mpr hanti.injective) (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨e, V.isVecLatHom, fun _ _ => rfl⟩

end FBLOverLattice
