import FBLOverLattice.Representation
import BanLat.Pi
import BanLat.Examples.CofK.Basic

/-! # The second, functional construction in Section 2

Both the quotient model and the closed function lattice are concrete. Their
canonical identification is contractive with inverse bounded by two; the
finite-family norm is not identified with the quotient norm in general.
-/

noncomputable section
open scoped BigOperators Topology
open Filter

universe u
namespace FBLOverLattice

/-- Section 2: finite-free-norm positively homogeneous functions, with pointwise operations. -/
def finiteHomogeneousSublattice (L : Type u) [Lattice L] :
    VectorSublattice (Dual L → ℝ) where
  carrier := {f | PositivelyHomogeneous f ∧ freeENorm f ≠ ⊤}
  zero_mem' := ⟨PositivelyHomogeneous.zero, by simp⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf.2, hg.2⟩) (freeENorm_add_le _ _)⟩
  smul_mem' := fun c _ hf => ⟨hf.1.smul c, by
    rw [freeENorm_smul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2⟩
  sup_mem' := fun hf hg => ⟨hf.1.sup hg.1,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf.2, hg.2⟩) (freeENorm_sup_le _ _)⟩

/-- Section 2: the ambient Banach lattice of homogeneous functions with finite free norm. -/
def FunctionSpace (L : Type u) [Lattice L] : Type u := finiteHomogeneousSublattice L

instance (L : Type u) [Lattice L] : AddCommGroup (FunctionSpace L) :=
  inferInstanceAs (AddCommGroup (finiteHomogeneousSublattice L))

instance (L : Type u) [Lattice L] : Lattice (FunctionSpace L) :=
  inferInstanceAs (Lattice (finiteHomogeneousSublattice L))

instance (L : Type u) [Lattice L] : IsOrderedAddMonoid (FunctionSpace L) :=
  inferInstanceAs (IsOrderedAddMonoid (finiteHomogeneousSublattice L))

instance (L : Type u) [Lattice L] : VectorLattice (FunctionSpace L) :=
  inferInstanceAs (VectorLattice (finiteHomogeneousSublattice L))

instance (L : Type u) [Lattice L] : Norm (FunctionSpace L) :=
  ⟨fun f => freeNorm f.val⟩

instance functionSpaceNormedAddCommGroup (L : Type u) [Lattice L] :
    NormedAddCommGroup (FunctionSpace L) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ) {
    norm_nonneg := fun _ => ENNReal.toReal_nonneg
    norm_smul := by
      intro c f
      change (freeENorm (c • f.val)).toReal = ‖c‖ * (freeENorm f.val).toReal
      rw [freeENorm_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
        Real.norm_eq_abs]
    norm_triangle := by
      intro f g
      change (freeENorm (f.val + g.val)).toReal ≤
        (freeENorm f.val).toReal + (freeENorm g.val).toReal
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.property.2, g.property.2⟩)
        (freeENorm_add_le _ _)).trans ENNReal.toReal_add_le
    norm_eq_zero_iff := by
      intro f
      constructor
      · intro h
        have hz : freeENorm f.val = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right f.property.2
        apply Subtype.ext
        funext φ
        have hφ := ofReal_abs_le_freeENorm f.val φ
        rw [hz] at hφ
        exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_zero_iff.mp hφ))
          (abs_nonneg _))
      · rintro rfl
        change (freeENorm (0 : Dual L → ℝ)).toReal = 0
        simp }

instance functionSpaceNormedVectorLattice (L : Type u) [Lattice L] :
    NormedVectorLattice (FunctionSpace L) where
  solid := by
    intro f g h
    exact ENNReal.toReal_mono g.property.2 (freeENorm_mono_abs (fun φ => h φ))
  norm_smul := by
    intro c f
    change (freeENorm (c • f.val)).toReal = ‖c‖ * (freeENorm f.val).toReal
    rw [freeENorm_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      Real.norm_eq_abs]

theorem functionSpace_eval_le {L : Type u} [Lattice L]
    (f : FunctionSpace L) (φ : Dual L) : |f.val φ| ≤ ‖f‖ :=
  (ENNReal.ofReal_le_iff_le_toReal f.property.2).mp (ofReal_abs_le_freeENorm f.val φ)

private def functionSpaceEvaluation {L : Type u} [Lattice L]
    (φ : Dual L) : FunctionSpace L →L[ℝ] ℝ :=
  ({ toFun := fun f => f.val φ
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : FunctionSpace L →ₗ[ℝ] ℝ).mkContinuous 1 (by
       intro f
       change ‖f.val φ‖ ≤ 1 * ‖f‖
       simpa only [Real.norm_eq_abs, one_mul] using functionSpace_eval_le f φ)

theorem sum_abs_functionSpace_le {L : Type u} [Lattice L]
    (f : FunctionSpace L) {n : ℕ} (φ : Fin n → Dual L) (hφ : Admissible φ) :
    ∑ i, |f.val (φ i)| ≤ ‖f‖ := by
  apply (ENNReal.ofReal_le_iff_le_toReal f.property.2).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (f.val (φ i)))]
  exact le_iSup_of_le n (le_iSup_of_le φ (le_iSup_of_le hφ le_rfl))

private theorem functionSpace_limit_sub_bound {L : Type u} [Lattice L]
    (v : ℕ → FunctionSpace L) (g : Dual L → ℝ)
    (hg : ∀ φ, Tendsto (fun m => (v m).val φ) atTop (𝓝 (g φ)))
    (N : ℕ) (r : ℝ) (hN : ∀ᶠ m in atTop, ‖v m - v N‖ ≤ r) :
    freeENorm (g - (v N).val) ≤ ENNReal.ofReal r := by
  refine iSup_le fun n => iSup_le fun φ => iSup_le fun hφ => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg ((g - (v N).val) (φ i)))]
  apply ENNReal.ofReal_le_ofReal
  have ht : Tendsto (fun m => ∑ i, |(v m).val (φ i) - (v N).val (φ i)|) atTop
      (𝓝 (∑ i, |g (φ i) - (v N).val (φ i)|)) :=
    tendsto_finsetSum _ fun i _ => ((hg (φ i)).sub tendsto_const_nhds).abs
  apply le_of_tendsto ht
  filter_upwards [hN] with m hm
  exact (sum_abs_functionSpace_le (v m - v N) φ hφ).trans hm

instance functionSpaceCompleteSpace (L : Type u) [Lattice L] :
    CompleteSpace (FunctionSpace L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun v hv => ?_
  have hpoint (φ : Dual L) : CauchySeq (fun n => (v n).val φ) :=
    (functionSpaceEvaluation φ).uniformContinuous.comp_cauchySeq hv
  choose g hg using fun φ => cauchySeq_tendsto_of_complete (hpoint φ)
  have hhom : PositivelyHomogeneous g := by
    intro r hr φ ψ h
    apply tendsto_nhds_unique (hg ψ)
    convert tendsto_const_nhds.mul (hg φ) using 1
    funext n
    exact (v n).property.1 r hr φ ψ h
  have hc := Metric.cauchySeq_iff.mp hv
  have hfinite : freeENorm g ≠ ⊤ := by
    obtain ⟨N, hN⟩ := hc 1 zero_lt_one
    have htail : ∀ᶠ m in atTop, ‖v m - v N‖ ≤ 1 := by
      filter_upwards [eventually_ge_atTop N] with m hm
      exact le_of_lt (by simpa only [dist_eq_norm] using hN m hm N le_rfl)
    have hdiff := functionSpace_limit_sub_bound v g hg N 1 htail
    have hdiff_fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdiff
    have hadd : freeENorm g ≤ freeENorm (g - (v N).val) + freeENorm (v N).val := by
      simpa only [sub_add_cancel] using freeENorm_add_le (g - (v N).val) (v N).val
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hdiff_fin, (v N).property.2⟩) hadd
  let gLimit : FunctionSpace L := ⟨g, hhom, hfinite⟩
  refine ⟨gLimit, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hc (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have htail : ∀ᶠ m in atTop, ‖v m - v n‖ ≤ ε / 2 := by
    filter_upwards [eventually_ge_atTop N] with m hm
    exact le_of_lt (by simpa only [dist_eq_norm] using hN m hm n hn)
  have hdiff := functionSpace_limit_sub_bound v g hg n (ε / 2) htail
  have hnorm : ‖gLimit - v n‖ ≤ ε / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by linarith) hdiff
  rw [dist_eq_norm, norm_sub_rev]
  linarith

instance functionSpaceBanachLattice (L : Type u) [Lattice L] :
    BanachLattice (FunctionSpace L) where

/-- Section 2: the coordinate evaluation as an element of the ambient function space. -/
def coordinateVector {L : Type u} [Lattice L] (x : L) : FunctionSpace L :=
  ⟨coordinate x, coordinate_homogeneous x,
    ne_top_of_le_ne_top ENNReal.one_ne_top (coordinate_freeENorm_le_one x)⟩

/-- Section 2: the closed vector sublattice generated by all evaluation functions. -/
def generatedFunctionLattice (L : Type u) [Lattice L] : VectorSublattice (FunctionSpace L) :=
  (VectorSublattice.generated (Set.range (coordinateVector (L := L)))).topologicalClosure

/-- Section 2: the functional model of the free Banach lattice. -/
abbrev FunctionModel (L : Type u) [Lattice L] := generatedFunctionLattice L

instance (L : Type u) [Lattice L] : BanachLattice (FunctionModel L) :=
  (generatedFunctionLattice L).banachLatticeCoe
    (VectorSublattice.isClosed_topologicalClosure _)

/-- Section 2: the quotient and functional constructions are canonically lattice
isomorphic, with forward norm at most one and inverse norm at most two. -/
theorem exists_functionModel_isomorphism (L : Type u) [DistribLattice L] [Nonempty L] :
    ∃ e : VecLatEquiv (FBL L) (FunctionModel L),
      (∀ f φ, (e f).val.val φ = repr f φ) ∧
      (∀ f, ‖e f‖ ≤ ‖f‖) ∧ (∀ g, ‖e.symm g‖ ≤ 2 * ‖g‖) := by
  let U : VecLatHom (FBL L) (FunctionSpace L) := {
    toFun := fun f => ⟨repr f, repr_homogeneous f, repr_freeENorm_ne_top f⟩
    map_add' := fun f g => Subtype.ext (funext fun φ => (evalCLM φ).map_add f g)
    map_smul' := fun r f => Subtype.ext (funext fun φ => (evalCLM φ).map_smul r f)
    map_sup' := fun f g => Subtype.ext (funext fun φ => (repr_isVecLatHom φ).map_sup' f g)
    map_inf' := fun f g => Subtype.ext (funext fun φ => (repr_isVecLatHom φ).map_inf' f g) }
  let Uc : FBL L →L[ℝ] FunctionSpace L := U.toContinuousLinearMap
  have hanti : AntilipschitzWith 2 Uc :=
    Uc.antilipschitz_of_bound (fun f => norm_le_two_freeNorm f)
  have hdelta (x : L) : U (delta x) = coordinateVector x :=
    Subtype.ext (funext fun φ => repr_delta x φ)
  have hrange : IsClosed (U.range : Set (FunctionSpace L)) :=
    hanti.isClosed_range Uc.uniformContinuous
  have htarget : (generatedFunctionLattice L : Set (FunctionSpace L)) ⊆ U.range := by
    apply closure_minimal _ hrange
    apply VectorSublattice.generated_le
    rintro _ ⟨x, rfl⟩
    exact ⟨delta x, hdelta x⟩
  let S : VectorSublattice (FBL L) := {
    carrier := {f | U f ∈ generatedFunctionLattice L}
    zero_mem' := by
      change U 0 ∈ generatedFunctionLattice L
      rw [map_zero]
      exact (generatedFunctionLattice L).zero_mem
    add_mem' := fun hf hg => by
      change U (_ + _) ∈ generatedFunctionLattice L
      rw [map_add]
      exact (generatedFunctionLattice L).add_mem hf hg
    smul_mem' := fun r _ hf => by
      change U (r • _) ∈ generatedFunctionLattice L
      rw [map_smul]
      exact (generatedFunctionLattice L).smul_mem r hf
    sup_mem' := fun hf hg => by
      change U (_ ⊔ _) ∈ generatedFunctionLattice L
      rw [SupHomClass.map_sup]
      exact (generatedFunctionLattice L).sup_mem hf hg }
  have hgen : (FVL L : Set (FBL L)) ⊆ S := by
    apply VectorSublattice.generated_le
    rintro _ ⟨x, rfl⟩
    change U (delta x) ∈ generatedFunctionLattice L
    rw [hdelta]
    exact subset_closure (VectorSublattice.subset_generated _ ⟨x, rfl⟩)
  have hclosed : IsClosed (S : Set (FBL L)) :=
    (VectorSublattice.isClosed_topologicalClosure _).preimage Uc.continuous
  have hmem (f : FBL L) : U f ∈ generatedFunctionLattice L :=
    closure_minimal hgen hclosed ((dense_FVL L) f)
  let V : VecLatHom (FBL L) (FunctionModel L) := {
    toFun := fun f => ⟨U f, hmem f⟩
    map_add' := fun f g => Subtype.ext (U.map_add' f g)
    map_smul' := fun r f => Subtype.ext (U.map_smul' r f)
    map_sup' := fun f g => Subtype.ext (U.map_sup' f g)
    map_inf' := fun f g => Subtype.ext (U.map_inf' f g) }
  have hinj : Function.Injective V := fun _ _ h =>
    hanti.injective (congrArg (fun g : FunctionModel L => g.val) h)
  have hsurj : Function.Surjective V := by
    intro g
    obtain ⟨f, hf⟩ := htarget g.property
    exact ⟨f, Subtype.ext hf⟩
  let e : VecLatEquiv (FBL L) (FunctionModel L) := {
    toLinearEquiv := LinearEquiv.ofBijective V.toLinearMap ⟨hinj, hsurj⟩
    map_sup' := V.map_sup'
    map_inf' := V.map_inf' }
  have hbound (f : FBL L) : ‖f‖ ≤ 2 * ‖e.toLinearEquiv f‖ := norm_le_two_freeNorm f
  refine ⟨e, fun _ _ => rfl, fun f => freeNorm_repr_le_norm f, ?_⟩
  exact fun g => (hbound (e.toLinearEquiv.symm g)).trans_eq
    (congrArg (fun h : FunctionModel L => 2 * ‖h‖) (e.toLinearEquiv.apply_symm_apply g))

/-- Norm comparison needed for the uniform-approximation arguments in Sections 4 and 6. -/
theorem norm_comparison {L : Type u} [DistribLattice L] [Nonempty L] (f : FBL L) :
    ‖asContinuousFunction f‖ ≤ ‖f‖ ∧ ‖f‖ ≤ 2 * ‖asContinuousFunction f‖ :=
  ⟨norm_asContinuousFunction_le f, norm_le_two_norm_asContinuousFunction f⟩

/-- Sections 3 and 5: the continuous positively homogeneous functions, with the sup norm. -/
def continuousHomogeneousSublattice (L : Type u) [Lattice L] :
    VectorSublattice C(Dual L, ℝ) where
  carrier := {f | PositivelyHomogeneous f}
  zero_mem' := PositivelyHomogeneous.zero
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun c _ hf => hf.smul c
  sup_mem' := fun hf hg => hf.sup hg

/-- The continuous homogeneous sublattice is closed for the uniform norm. -/
theorem continuousHomogeneous_isClosed (L : Type u) [Lattice L] :
    IsClosed (continuousHomogeneousSublattice L : Set C(Dual L, ℝ)) := by
  change IsClosed {f : C(Dual L, ℝ) | ∀ r : ℝ, 0 ≤ r → ∀ φ ψ : Dual L,
    (∀ x, ψ.val x = r * φ.val x) → f ψ = r * f φ}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun r => isClosed_iInter fun _ =>
    isClosed_iInter fun φ => isClosed_iInter fun ψ => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_eval_const ψ)
    (continuous_const.mul (continuous_eval_const φ))

/-- Section 3: a concrete AM-space model, with its equivalent uniform norm. -/
abbrev AMModel (L : Type u) [Lattice L] := continuousHomogeneousSublattice L

instance (L : Type u) [Lattice L] : BanachLattice (AMModel L) :=
  (continuousHomogeneousSublattice L).banachLatticeCoe (continuousHomogeneous_isClosed L)

instance amModelAMSpace (L : Type u) [Lattice L] : AMSpace (AMModel L) where
  norm_add_eq_max_of_inf_eq_zero := by
    intro f g h
    change ‖f.val + g.val‖ = max ‖f.val‖ ‖g.val‖
    exact AMSpace.norm_add_eq_max_of_inf_eq_zero
      (congrArg (fun h : AMModel L => h.val) h)

/-- Section 3, recalled from AMCRARZ2022b: lattice isomorphism to an AM-space.
The isomorphism is canonical on functions, but is not asserted to be isometric. -/
theorem exists_AM_representation (L : Type u) [DistribLattice L] [Nonempty L] :
    ∃ e : VecLatEquiv (FBL L) (AMModel L), ∀ f φ, (e f).val φ = repr f φ := by
  let T : VecLatHom (FBL L) (AMModel L) := {
    toFun := fun f => ⟨asContinuousFunction f, repr_homogeneous f⟩
    map_add' := fun f g => Subtype.ext (ContinuousMap.ext fun φ => (evalCLM φ).map_add f g)
    map_smul' := fun r f => Subtype.ext (ContinuousMap.ext fun φ => (evalCLM φ).map_smul r f)
    map_sup' := fun f g => Subtype.ext (ContinuousMap.ext fun φ =>
      (repr_isVecLatHom φ).map_sup' f g)
    map_inf' := fun f g => Subtype.ext (ContinuousMap.ext fun φ =>
      (repr_isVecLatHom φ).map_inf' f g) }
  have hinj : Function.Injective T := by
    intro f g h
    apply repr_injective
    exact congrArg (fun h : AMModel L => (h.val : Dual L → ℝ)) h
  have hsurj : Function.Surjective T := by
    intro g
    obtain ⟨f, hf⟩ := exists_repr_of_continuous_homogeneous g.val g.val.continuous g.property
    exact ⟨f, Subtype.ext (ContinuousMap.ext (congrFun hf))⟩
  let e : VecLatEquiv (FBL L) (AMModel L) := {
    toLinearEquiv := LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurj⟩
    map_sup' := T.map_sup'
    map_inf' := T.map_inf' }
  exact ⟨e, fun _ _ => rfl⟩

end FBLOverLattice
