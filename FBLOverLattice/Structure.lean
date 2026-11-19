import FBLOverLattice.FunctionalModel
import FBLOverLattice.LatticeSeparation
import FBLOverLattice.DenseSublattice
import FBLOverLattice.DensityBounds
import FBLOverLattice.ChainOrderDensity
import FBLOverLattice.Nakano
import FBLOverLattice.DualPaths
import FBLOverLattice.StrongUnitEndpoints
import FBLOverLattice.SupportedBounds
import FBLOverLattice.BoundaryModel
import FBLOverLattice.QuasiInteriorModel
import FBLOverLattice.ConnectedRepresentation
import BanLat.OrderUnit
import BanLat.OrderDense
import BanLat.QuasiInteriorPoint
import BanLat.Examples.CofK.Basic
import BanLat.Atom
import BanLat.Substructures.Band.BandProjection.Basic

/-! # Statements of Sections 3–6 of `paper.tex` -/

noncomputable section
open scoped BigOperators
open TopologicalSpace

universe u v
namespace FBLOverLattice

/-- Section 3: existence of a minimum and a maximum, without choosing them. -/
def HasEndpoints (L : Type u) [PartialOrder L] : Prop :=
  ∃ a b : L, ∀ x : L, a ≤ x ∧ x ≤ b

/-- Section 3: the endpoint strong unit. -/
def endpointUnit {L : Type u} [Lattice L] (a b : L) : FBL L :=
  |delta a| ⊔ |delta b|

/-- Section 3: the compact boundary `K_L` associated with chosen endpoints. -/
def Boundary {L : Type u} [Lattice L] (a b : L) :=
  {φ : Dual L // max |φ.val a| |φ.val b| = 1}

instance {L : Type u} [Lattice L] (a b : L) : TopologicalSpace (Boundary a b) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

instance {L : Type u} [Lattice L] (a b : L) : T2Space (Boundary a b) :=
  inferInstanceAs (T2Space (Subtype _))

instance boundaryCompactSpace {L : Type u} [Lattice L] (a b : L) :
    CompactSpace (Boundary a b) where
  isCompact_univ := by
    have hc : Continuous (fun φ : Dual L => max |φ.val a| |φ.val b|) :=
      (((continuous_apply a).comp continuous_subtype_val).abs.max
        ((continuous_apply b).comp continuous_subtype_val).abs)
    exact isCompact_iff_isCompact_univ.mp (IsClosed.isCompact (X := Dual L)
      (isClosed_eq hc continuous_const))

/-- Section 3: the concrete restriction to `K_L`. -/
def boundaryRestriction {L : Type u} [Lattice L] [Nonempty L] (a b : L)
    (f : FBL L) : C(Boundary a b, ℝ) :=
  (asContinuousFunction f).comp ⟨Subtype.val, continuous_subtype_val⟩

/-- Section 3, recalled from AMCRARZ2022a: the endpoint element is a strong unit. -/
theorem endpointUnit_strong {L : Type u} [DistribLattice L] [Nonempty L]
    (a b : L) (ha : ∀ x, a ≤ x) (hb : ∀ x, x ≤ b) :
    StrongOrderUnit (endpointUnit a b) := by
  refine ⟨(abs_nonneg (delta a)).trans le_sup_left, fun f => ⟨‖f‖, norm_nonneg f, ?_⟩⟩
  apply (le_iff_repr_le _ _).mpr
  intro φ
  simpa only [endpointUnit, repr_abs, repr_smul, repr_sup, repr_delta] using
    abs_repr_le_norm_mul_endpoints a b ha hb f φ

/-- Section 3, recalled C(K) representation, with its canonical restriction map. -/
theorem boundary_representation {L : Type u} [DistribLattice L] [Nonempty L]
    (a b : L) (ha : ∀ x, a ≤ x) (hb : ∀ x, x ≤ b) :
    ∃ e : FBL L ≃L[ℝ] C(Boundary a b, ℝ),
      IsVecLatHom (e : FBL L → C(Boundary a b, ℝ)) ∧
      ∀ f, e f = boundaryRestriction a b f := by
  let : CompactSpace {φ : Dual L // max |φ.val a| |φ.val b| = 1} :=
    inferInstanceAs (CompactSpace (Boundary a b))
  obtain ⟨e, he, heval⟩ := endpoint_boundary_representation a b ha hb
  exact ⟨e, he, fun f => ContinuousMap.ext (heval f)⟩

/-- Lemma 3.1 (`lem:strong-separation`). -/
theorem strong_separation {L : Type u} [DistribLattice L]
    (x y : L) (h : ¬ y ≤ x) :
    ∃ φ : Dual L, φ.val x = 0 ∧ φ.val y = 1 ∧ ∀ z, 0 ≤ φ.val z := by
  obtain ⟨φ, hx, hy, hφ⟩ := exists_separating_latticeHom x y h
  exact ⟨⟨φ, map_sup φ, map_inf φ, fun z =>
    (abs_of_nonneg (hφ z).1).trans_le (hφ z).2⟩, hx, hy, fun z => (hφ z).1⟩

/-- Theorem 3.2 (`thm:strongunit`). -/
theorem strongUnit_iff_endpoints (L : Type u) [DistribLattice L] [Nonempty L] :
    (∃ f : FBL L, StrongOrderUnit f) ↔ HasEndpoints L := by
  constructor
  · rintro ⟨f, hf⟩
    exact strongOrderUnit_has_endpoints f hf
  · rintro ⟨a, b, h⟩
    exact ⟨endpointUnit a b, endpointUnit_strong a b (fun x => (h x).1) (fun x => (h x).2)⟩

/-- Corollary 3.3, using the author's uniform-constant strong Nakano property. -/
theorem strongNakano_iff_endpoints (L : Type u) [DistribLattice L] [Nonempty L] :
    PaperStrongNakano (FBL L) ↔ HasEndpoints L := by
  constructor
  · intro h
    obtain ⟨e, _⟩ := exists_AM_representation L
    exact (strongUnit_iff_endpoints L).mp (strongUnit_of_nakano_of_equiv_AM e h)
  · intro h
    obtain ⟨e, he⟩ := (strongUnit_iff_endpoints L).mpr h
    exact paperStrongNakano_of_strongOrderUnit e he

/-- Theorem 4.1 (`thm:density`). -/
theorem density_FBL (L : Type u) [DistribLattice L] [Nonempty L] :
    densityCharacter (FBL L) = max Cardinal.aleph0 (Cardinal.mk L) :=
  density_FBL_eq L

/-- The generator separation estimate used in Theorem 4.1. -/
theorem generators_separated {L : Type u} [DistribLattice L] (x y : L) (h : x ≠ y) :
    1 ≤ ‖delta x - delta y‖ :=
  delta_separation x y h

/-- Remark 4.2. -/
theorem separable_iff_countable (L : Type u) [DistribLattice L] [Nonempty L] :
    SeparableSpace (FBL L) ↔ Countable L := by
  rw [separableSpace_iff_densityCharacter_le_aleph0, density_FBL, max_le_iff]
  simp only [le_refl, true_and, Cardinal.mk_le_aleph0_iff]

/-- Proposition 4.3 (`prop:interval-density`), both cardinal bounds. -/
theorem interval_density_bounds {L : Type u} [DistribLattice L] [Nonempty L]
    (a b : L) (h : a < b) :
    max Cardinal.aleph0 (Cardinal.mk (Set.Icc a b)) ≤
        densityCharacter (Set.Icc (delta a) (delta b)) ∧
      densityCharacter (Set.Icc (delta a) (delta b)) ≤
        max Cardinal.aleph0 (Cardinal.mk L) := by
  let : Nonempty (Set.Icc (delta a) (delta b)) :=
    ⟨⟨delta a, le_rfl, OrderHomClass.monotone delta h.le⟩⟩
  exact ⟨interval_density_lower a b h,
    (densityCharacter_le_of_isEmbedding Topology.IsEmbedding.subtypeVal).trans (density_FBL_upper L)⟩

/-- Corollary 4.8 (`cor:order-dense-maxmin`). -/
theorem orderDense_FVL_of_endpoints (L : Type u) [DistribLattice L] [Nonempty L]
    (h : HasEndpoints L) : (FVL L).IsOrderDense := by
  obtain ⟨a, b, hab⟩ := h
  intro f hfpos
  obtain ⟨A, _, hf⟩ := countable_support f
  exact exists_FVL_pos_below_of_supported_between A a b
    (fun x _ => (hab x).1) (fun x _ => (hab x).2) f hf hfpos

/-- Section 4: every countable subset has a common lower and upper bound. -/
def CountablyOrderBounded (L : Type u) [PartialOrder L] : Prop :=
  ∀ A : Set L, A.Countable → ∃ a b : L, ∀ x ∈ A, a ≤ x ∧ x ≤ b

/-- Theorem 4.9 (`thm:order dense cob`), forward direction. -/
theorem orderDense_FVL_of_countablyOrderBounded (L : Type u)
    [DistribLattice L] [Nonempty L] (h : CountablyOrderBounded L) :
    (FVL L).IsOrderDense := by
  intro f hfpos
  obtain ⟨A, hA, hf⟩ := countable_support f
  obtain ⟨a, b, hab⟩ := h A hA
  exact exists_FVL_pos_below_of_supported_between A a b
    (fun x hx => (hab x hx).1) (fun x hx => (hab x hx).2) f hf hfpos

/-- Theorem 4.9, the converse for totally ordered lattices. -/
theorem countablyOrderBounded_of_orderDense_FVL (L : Type u)
    [LinearOrder L] [Nonempty L] (h : (FVL L).IsOrderDense) :
    CountablyOrderBounded L := by
  intro A hA
  obtain ⟨a, ha⟩ := countable_bddBelow_of_orderDense_FVL h A hA
  obtain ⟨b, hb⟩ := countable_bddAbove_of_orderDense_FVL h A hA
  exact ⟨a, b, fun x hx => ⟨ha hx, hb hx⟩⟩

/-- Definition 5.3: the cozero set of a function. -/
def cozero {X : Type v} (f : X → ℝ) : Set X := {x | f x ≠ 0}

/-- Definition 5.3: the union of the cozero sets of a family. -/
def familyCozero {X : Type v} (W : Set (X → ℝ)) : Set X :=
  {x | ∃ f ∈ W, f x ≠ 0}

/-- The cozero identity used in Theorem 5.4. -/
theorem familyCozero_repr (L : Type u) [DistribLattice L] [Nonempty L] :
    familyCozero (Set.range (repr (L := L))) = {φ | φ ≠ zeroDual L} := by
  ext φ
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, hf⟩ rfl
    exact hf (repr_zeroDual f)
  · intro hφ
    have hx : ∃ x, φ.val x ≠ 0 := by
      by_contra! hn
      exact hφ (Subtype.ext (funext hn))
    obtain ⟨x, hx⟩ := hx
    exact ⟨repr (delta x), ⟨delta x, rfl⟩, by simpa only [repr_delta] using hx⟩

/-- Theorem 5.4 (`thm:no proj bands`). -/
theorem projectionBand_trivial (L : Type u) [DistribLattice L] [Nontrivial L]
    (B : ProjectionBand (FBL L)) :
    (B : Set (FBL L)) = {0} ∨ (B : Set (FBL L)) = Set.univ :=
  projectionBand_trivial_of_preconnected (punctured_dual_pathConnected L).isConnected.isPreconnected B

/-- Dedekind sigma-completeness as a property of the *existing* order, without
introducing another potentially incompatible lattice instance. -/
def IsDedekindSigmaComplete (X : Type u) [PartialOrder X] : Prop :=
  ∀ A : Set X, A.Countable → A.Nonempty → BddAbove A → ∃ x, IsLUB A x

/-- Corollary 5.5(1). -/
theorem not_dedekindSigmaComplete (L : Type u) [DistribLattice L] [Nontrivial L] :
    ¬ IsDedekindSigmaComplete (FBL L) :=
  not_sigmaComplete_of_projectionBands_trivial (projectionBand_trivial L)

/-- Corollary 5.5(2). -/
theorem not_orderContinuousNorm (L : Type u) [DistribLattice L] [Nontrivial L] :
    ¬ IsOrderContinuousNorm (FBL L) :=
  not_orderContinuous_of_projectionBands_trivial (projectionBand_trivial L)

/-- Corollary 5.5(3). -/
theorem no_atoms (L : Type u) [DistribLattice L] [Nontrivial L] :
    ∀ f : FBL L, ¬ IsVLAtom f :=
  no_atoms_of_projectionBands_trivial (projectionBand_trivial L)

/-- Corollary 5.6, with no nontriviality hypothesis in the source. -/
theorem abs_delta_weakOrderUnit {L : Type u} [DistribLattice L] (x : L) :
    WeakOrderUnit |delta x| := by
  let : Nonempty L := ⟨x⟩
  refine ⟨abs_nonneg _, fun f hf => ?_⟩
  apply repr_injective
  refine Continuous.ext_on
    (interior_eq_empty_iff_dense_compl.mp (coordinate_zero_empty_interior x))
    (continuous_repr f) (continuous_repr 0) ?_
  intro φ hφ
  have hmin := congrArg (fun g : FBL L => repr g φ) hf
  change repr (|f| ⊓ abs (abs (delta x))) φ = repr 0 φ at hmin
  rw [repr_inf, repr_abs, repr_abs, repr_abs, repr_delta, abs_abs] at hmin
  change min |(evalCLM φ) f| |φ.val x| = (evalCLM φ) 0 at hmin
  rw [map_zero] at hmin
  change (evalCLM φ) f = (evalCLM φ) 0
  rw [map_zero]
  rcases le_total |(evalCLM φ) f| |φ.val x| with h | h
  · exact abs_eq_zero.mp ((min_eq_left h).symm.trans hmin)
  · exact False.elim (hφ (abs_eq_zero.mp ((min_eq_right h).symm.trans hmin)))

/-- Section 6: a subset separates nonzero dual homomorphisms from zero. -/
def Separating {L : Type u} [Lattice L] (S : Set L) : Prop :=
  ∀ φ : Dual L, φ ≠ zeroDual L → ∃ s ∈ S, φ.val s ≠ 0

/-- Theorem 6.1 (`thm:quasi-interior-fbl`). -/
theorem quasiInteriorPoint_iff (L : Type u) [DistribLattice L] [Nonempty L] :
    (∃ u : FBL L, QuasiInteriorPoint u) ↔
      ∃ S : Set L, S.Countable ∧ Separating S :=
  exists_quasiInterior_iff_countable_separating

/-- Section 6: the proposed quasi-interior point, with indexing starting at zero. -/
def separatingSeries {L : Type u} [Lattice L] (s : ℕ → L) : FBL L :=
  ∑' n : ℕ, (2 : ℝ) ^ (-(n + 1 : ℤ)) • |delta (s n)|

/-- Section 6: the defining series is norm summable. -/
theorem summable_separatingSeries {L : Type u} [Lattice L] (s : ℕ → L) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (-(n + 1 : ℤ)) • |delta (s n)|) :=
  summable_generator_series s

/-- Section 6: the series associated with a separating sequence is quasi-interior. -/
theorem separatingSeries_quasiInteriorPoint {L : Type u} [DistribLattice L]
    [Nonempty L] (s : ℕ → L) (h : Separating (Set.range s)) :
    QuasiInteriorPoint (separatingSeries s) := by
  apply quasiInterior_generator_series s
  intro φ hφ
  obtain ⟨x, ⟨n, rfl⟩, hn⟩ := h φ hφ
  exact ⟨n, hn⟩

/-- Section 6: positive truncation into the principal ideal. -/
def truncate {L : Type u} [Lattice L] (f u : FBL L) (n : ℕ) : FBL L :=
  (f ⊓ (n : ℝ) • u) ⊔ (-(n : ℝ) • u)

/-- The norm approximation needed to finish the converse of Theorem 6.1. -/
theorem truncate_tendsto_of_strictlyPositive {L : Type u} [DistribLattice L]
    [Nonempty L] (u : FBL L) (hu : 0 ≤ u)
    (hp : ∀ φ : Dual L, φ ≠ zeroDual L → 0 < repr u φ) (f : FBL L) :
    Filter.Tendsto (fun n => truncate f u n) Filter.atTop (nhds f) :=
  symmetric_truncation_tendsto u hu hp f

end FBLOverLattice
