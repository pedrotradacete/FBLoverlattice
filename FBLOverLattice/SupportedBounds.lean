import FBLOverLattice.EndpointBounds

/-! # Norm bounds and order approximation on bounded generating supports -/

noncomputable section
namespace FBLOverLattice

private theorem clip_sup (x y t : ℝ) :
    ((x ⊔ y) ⊓ t) ⊔ -t = ((x ⊓ t) ⊔ -t) ⊔ ((y ⊓ t) ⊔ -t) := by
  rw [inf_sup_right]
  simp only [sup_sup_sup_comm, sup_idem]

private theorem clip_inf (x y t : ℝ) :
    ((x ⊓ y) ⊓ t) ⊔ -t = ((x ⊓ t) ⊔ -t) ⊓ ((y ⊓ t) ⊔ -t) := by
  rw [← sup_inf_right]
  congr 1
  simpa only [inf_idem] using (inf_inf_inf_comm x t y t).symm

theorem abs_repr_le_norm_mul_support_endpoints {L : Type*} [Lattice L] [Nonempty L]
    (A : Set L) (a b : L) (ha : ∀ x ∈ A, a ≤ x) (hb : ∀ x ∈ A, x ≤ b)
    (f : FBL L) (hf : f ∈ (VectorSublattice.generated (delta '' A)).topologicalClosure)
    (φ : Dual L) : |repr f φ| ≤ ‖f‖ * max |φ.val a| |φ.val b| := by
  let t := max |φ.val a| |φ.val b|
  have ht : 0 ≤ t := (abs_nonneg _).trans (le_max_left _ _)
  have ht1 : t ≤ 1 := max_le (φ.property.2.2 a) (φ.property.2.2 b)
  have hφ (x : L) (hx : x ∈ A) : |φ.val x| ≤ t :=
    abs_le_max_abs_abs (OrderHomClass.monotone (dualHom φ) (ha x hx))
      (OrderHomClass.monotone (dualHom φ) (hb x hx))
  by_cases hz : t = 0
  · have heq : repr f φ = repr f (zeroDual L) := by
      apply repr_eq_of_agree_on_generatedClosure f A hf
      intro x hx
      change φ.val x = 0
      apply abs_eq_zero.mp
      exact le_antisymm (by simpa only [hz] using hφ x hx) (abs_nonneg _)
    rw [heq, repr_zeroDual, abs_zero]
    change 0 ≤ ‖f‖ * t
    exact mul_nonneg (norm_nonneg f) ht
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
    have hclip (x : L) : |(φ.val x ⊓ t) ⊔ -t| ≤ t := by
      apply abs_le.mpr
      exact ⟨le_sup_right, sup_le inf_le_right (by linarith)⟩
    let θ : Dual L := ⟨fun x => (φ.val x ⊓ t) ⊔ -t, by
      refine ⟨?_, ?_, fun x => (hclip x).trans ht1⟩
      · intro x y
        exact (congrArg (fun s : ℝ => (s ⊓ t) ⊔ -t) (φ.property.1 x y)).trans
          (clip_sup (φ.val x) (φ.val y) t)
      · intro x y
        exact (congrArg (fun s : ℝ => (s ⊓ t) ⊔ -t) (φ.property.2.1 x y)).trans
          (clip_inf (φ.val x) (φ.val y) t)⟩
    have heq : repr f φ = repr f θ := by
      apply repr_eq_of_agree_on_generatedClosure f A hf
      intro x hx
      change φ.val x = (φ.val x ⊓ t) ⊔ -t
      rw [inf_eq_left.mpr (abs_le.mp (hφ x hx)).2,
        sup_eq_left.mpr (abs_le.mp (hφ x hx)).1]
    let ψ : Dual L := ⟨fun x => θ.val x / t,
      fun x y => (congrArg (fun s : ℝ => s / t) (θ.property.1 x y)).trans
        (max_div_div_right ht _ _).symm,
      fun x y => (congrArg (fun s : ℝ => s / t) (θ.property.2.1 x y)).trans
        (min_div_div_right ht _ _).symm,
      fun x => by
        rw [abs_div, abs_of_nonneg ht]
        exact (div_le_one htpos).mpr (hclip x)⟩
    have hhom : repr f θ = t * repr f ψ :=
      repr_homogeneous f t ht ψ θ (fun x => (mul_div_cancel₀ (θ.val x) hz).symm)
    rw [heq, hhom, abs_mul, abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left (abs_repr_le_norm f ψ) ht).trans_eq (mul_comm t ‖f‖)

theorem exists_FVL_pos_below_of_supported_between {L : Type*} [Lattice L] [Nonempty L]
    (A : Set L) (a b : L) (ha : ∀ x ∈ A, a ≤ x) (hb : ∀ x ∈ A, x ≤ b)
    (f : FBL L) (hf : f ∈ (VectorSublattice.generated (delta '' A)).topologicalClosure)
    (hfpos : 0 < f) : ∃ g ∈ FVL L, 0 < g ∧ g ≤ f := by
  have hpos : ∃ φ : Dual L, 0 < repr f φ := by
    by_contra hn
    push Not at hn
    apply not_le_of_gt hfpos
    exact (le_iff_repr_le _ _).mpr (by simpa only [repr_zero] using hn)
  obtain ⟨φ, hφ⟩ := hpos
  let ε := repr f φ / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hf ε hε
  have hnorm : ‖f - g‖ < ε := by simpa only [dist_eq_norm] using hdist
  let e : FBL L := |delta a| ⊔ |delta b|
  have he : e ∈ FVL L := (FVL L).sup_mem
    ((FVL L).abs_mem (VectorSublattice.subset_generated _ ⟨a, rfl⟩))
    ((FVL L).abs_mem (VectorSublattice.subset_generated _ ⟨b, rfl⟩))
  have hsubset : (VectorSublattice.generated (delta '' A) : Set (FBL L)) ⊆ FVL L := by
    apply VectorSublattice.generated_le
    rintro _ ⟨x, _, rfl⟩
    exact VectorSublattice.subset_generated _ ⟨x, rfl⟩
  have hgFVL : g ∈ FVL L := hsubset hg
  let q : FBL L := (g - ε • e) ⊔ 0
  have hq : q ∈ FVL L := (FVL L).sup_mem
    ((FVL L).sub_mem hgFVL ((FVL L).smul_mem ε he)) (FVL L).zero_mem
  have hdiff : f - g ∈ (VectorSublattice.generated (delta '' A)).topologicalClosure :=
    (VectorSublattice.generated (delta '' A)).topologicalClosure.sub_mem hf (subset_closure hg)
  have hqle : q ≤ f := by
    apply (le_iff_repr_le _ _).mpr
    intro ψ
    have ht : 0 ≤ max |ψ.val a| |ψ.val b| := (abs_nonneg _).trans (le_max_left _ _)
    have hbound := (abs_repr_le_norm_mul_support_endpoints A a b ha hb (f - g) hdiff ψ).trans
      (mul_le_mul_of_nonneg_right hnorm.le ht)
    rw [repr_sub] at hbound
    have hlow := (abs_le.mp hbound).1
    have hfψ : 0 ≤ repr f ψ := by
      simpa only [repr_zero] using (le_iff_repr_le 0 f).mp hfpos.le ψ
    simp only [q, e, repr_sup, repr_sub, repr_smul, repr_abs, repr_delta, repr_zero]
    exact max_le (by linarith) hfψ
  have hqφ : 0 < repr q φ := by
    have hbound := (abs_repr_le_norm (f - g) φ).trans_lt hnorm
    rw [repr_sub] at hbound
    have ht : max |φ.val a| |φ.val b| ≤ 1 := max_le (φ.property.2.2 a) (φ.property.2.2 b)
    have hεt := mul_le_mul_of_nonneg_left ht hε.le
    have hlow := (abs_lt.mp hbound).2
    have hstrict : 0 < repr g φ - ε * max |φ.val a| |φ.val b| := by
      dsimp [ε] at *
      linarith
    simp only [q, e, repr_sup, repr_sub, repr_smul, repr_abs, repr_delta, repr_zero]
    exact hstrict.trans_le (le_max_left _ _)
  refine ⟨q, hq, lt_of_le_of_ne le_sup_right ?_, hqle⟩
  intro hz
  rw [← hz, repr_zero] at hqφ
  exact lt_irrefl _ hqφ

end FBLOverLattice
