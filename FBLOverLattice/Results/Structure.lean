import FBLOverLattice.Representation.FunctionModel
import FBLOverLattice.Lattice.Separation
import FBLOverLattice.Density.DenseSublattice
import FBLOverLattice.Density.Bounds
import FBLOverLattice.Density.Chains
import FBLOverLattice.Order.Nakano
import FBLOverLattice.Order.DualPaths
import FBLOverLattice.Order.StrongUnitEndpoints
import FBLOverLattice.Density.SupportedBounds
import FBLOverLattice.Representation.Boundary
import FBLOverLattice.Order.QuasiInterior
import FBLOverLattice.Order.Bands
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

/-- Endpoint condition in Theorem 3.2: existence of a minimum and a maximum, without choosing them. -/
def HasEndpoints (L : Type u) [PartialOrder L] : Prop :=
  ∃ a b : L, ∀ x : L, a ≤ x ∧ x ≤ b

/-- Strong unit used in the forward implication of Theorem 3.2: the endpoint strong unit. -/
def endpointUnit {L : Type u} [Lattice L] (a b : L) : FBL L :=
  |delta a| ⊔ |delta b|

/-- Section 3: the compact boundary `K_L` associated with chosen endpoints. -/
def Boundary {L : Type u} [Lattice L] (a b : L) :=
  {φ : Dual L // max |φ.val a| |φ.val b| = 1}

/-- The endpoint boundary carries the subspace topology of the scalar character space. -/
instance {L : Type u} [Lattice L] (a b : L) : TopologicalSpace (Boundary a b) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- The endpoint boundary is Hausdorff as a subspace of the product of real coordinate spaces. -/
instance {L : Type u} [Lattice L] (a b : L) : T2Space (Boundary a b) :=
  inferInstanceAs (T2Space (Subtype _))

/-- The endpoint boundary is compact because its defining maximum-modulus
condition is closed in the compact character space. -/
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

/-- Forward implication of Theorem 3.2: the endpoint element is a strong unit. Section 3 recalls
this assertion from AMCRARZ2022a, Lemma 2.5. -/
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

/-- Lemma 3.1 (`lem:strong-separation`): if `y` is not below `x`, a nonnegative
bounded lattice character takes value zero at `x` and one at `y`. -/
theorem strong_separation {L : Type u} [DistribLattice L]
    (x y : L) (h : ¬ y ≤ x) :
    ∃ φ : Dual L, φ.val x = 0 ∧ φ.val y = 1 ∧ ∀ z, 0 ≤ φ.val z := by
  obtain ⟨φ, hx, hy, hφ⟩ := exists_separating_latticeHom x y h
  exact ⟨⟨φ, map_sup φ, map_inf φ, fun z =>
    (abs_of_nonneg (hφ z).1).trans_le (hφ z).2⟩, hx, hy, fun z => (hφ z).1⟩

/-- Theorem 3.2 (`thm:strongunit`): the free Banach lattice has a strong order
unit exactly when the generating distributive lattice has a minimum and a maximum. -/
theorem strongUnit_iff_endpoints (L : Type u) [DistribLattice L] [Nonempty L] :
    (∃ f : FBL L, StrongOrderUnit f) ↔ HasEndpoints L := by
  constructor
  · rintro ⟨f, hf⟩
    exact strongOrderUnit_has_endpoints f hf
  · rintro ⟨a, b, h⟩
    exact ⟨endpointUnit a b, endpointUnit_strong a b (fun x => (h x).1) (fun x => (h x).2)⟩

/-- Corollary 3.3: the uniform-constant strong Nakano property holds exactly
when the generating lattice has endpoints. The constant in `PaperStrongNakano`
is independent of the directed positive family, as clarified by the author. -/
theorem strongNakano_iff_endpoints (L : Type u) [DistribLattice L] [Nonempty L] :
    PaperStrongNakano (FBL L) ↔ HasEndpoints L := by
  constructor
  · intro h
    obtain ⟨e, _⟩ := exists_AM_representation L
    exact (strongUnit_iff_endpoints L).mp (strongUnit_of_nakano_of_equiv_AM e h)
  · intro h
    obtain ⟨e, he⟩ := (strongUnit_iff_endpoints L).mpr h
    exact paperStrongNakano_of_strongOrderUnit e he

/-- Theorem 4.1 (`thm:density`): the density character of the free lattice on
a nonempty distributive lattice is `max aleph0 |L|`. -/
theorem density_FBL (L : Type u) [DistribLattice L] [Nonempty L] :
    densityCharacter (FBL L) = max Cardinal.aleph0 (Cardinal.mk L) :=
  density_FBL_eq L

/-- The generator separation estimate used in Theorem 4.1. -/
theorem generators_separated {L : Type u} [DistribLattice L] (x y : L) (h : x ≠ y) :
    1 ≤ ‖delta x - delta y‖ :=
  delta_separation x y h

/-- Remark 4.2: the free Banach lattice is separable exactly when its nonempty
distributive generating lattice is countable. -/
theorem separable_iff_countable (L : Type u) [DistribLattice L] [Nonempty L] :
    SeparableSpace (FBL L) ↔ Countable L := by
  rw [separableSpace_iff_densityCharacter_le_aleph0, density_FBL, max_le_iff]
  simp only [le_refl, true_and, Cardinal.mk_le_aleph0_iff]

/-- Proposition 4.3 (`prop:interval-density`): the density character of the
interval between `delta a` and `delta b` lies between `max aleph0 |[a, b]|`
and `max aleph0 |L|` when `a < b`. -/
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

/-- Corollary 4.8 (`cor:order-dense-maxmin`): endpoints in the generating
lattice make its algebraically generated vector sublattice order dense in `FBL L`. -/
theorem orderDense_FVL_of_endpoints (L : Type u) [DistribLattice L] [Nonempty L]
    (h : HasEndpoints L) : (FVL L).IsOrderDense := by
  obtain ⟨a, b, hab⟩ := h
  intro f hfpos
  obtain ⟨A, _, hf⟩ := countable_support f
  exact exists_FVL_pos_below_of_supported_between A a b
    (fun x _ => (hab x).1) (fun x _ => (hab x).2) f hf hfpos

/-- Countable order-boundedness condition in Theorem 4.9: every countable subset has a common lower
and upper bound. -/
def CountablyOrderBounded (L : Type u) [PartialOrder L] : Prop :=
  ∀ A : Set L, A.Countable → ∃ a b : L, ∀ x ∈ A, a ≤ x ∧ x ≤ b

/-- Theorem 4.9 (`thm:order dense cob`): if every countable subset of `L` is
order bounded, every positive nonzero free-lattice element majorizes a positive
nonzero algebraic lattice expression. -/
theorem orderDense_FVL_of_countablyOrderBounded (L : Type u)
    [DistribLattice L] [Nonempty L] (h : CountablyOrderBounded L) :
    (FVL L).IsOrderDense := by
  intro f hfpos
  obtain ⟨A, hA, hf⟩ := countable_support f
  obtain ⟨a, b, hab⟩ := h A hA
  exact exists_FVL_pos_below_of_supported_between A a b
    (fun x hx => (hab x hx).1) (fun x hx => (hab x hx).2) f hf hfpos

/-- Theorem 4.9, converse for chains: order density of the algebraic free
lattice forces every countable subset of the generating chain to be order bounded. -/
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

/-- Cozero-set identity in the proof of Theorem 5.4: the union of the cozero sets of all represented
free-lattice elements is exactly the punctured character space; coordinate functions detect each
nonzero character. -/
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

/-- Theorem 5.4 (`thm:no proj bands`): the free lattice on a nontrivial
distributive lattice has no projection bands other than zero and the whole space. -/
theorem projectionBand_trivial (L : Type u) [DistribLattice L] [Nontrivial L]
    (B : ProjectionBand (FBL L)) :
    (B : Set (FBL L)) = {0} ∨ (B : Set (FBL L)) = Set.univ :=
  projectionBand_trivial_of_preconnected (punctured_dual_pathConnected L).isConnected.isPreconnected B

/-- Order-completeness property appearing in Corollary 5.5(1): Dedekind sigma-completeness as a
property of the *existing* order, without introducing another potentially incompatible lattice
instance. -/
def IsDedekindSigmaComplete (X : Type u) [PartialOrder X] : Prop :=
  ∀ A : Set X, A.Countable → A.Nonempty → BddAbove A → ∃ x, IsLUB A x

/-- Corollary 5.5(1): the free lattice on a nontrivial distributive lattice
is not Dedekind sigma-complete. -/
theorem not_dedekindSigmaComplete (L : Type u) [DistribLattice L] [Nontrivial L] :
    ¬ IsDedekindSigmaComplete (FBL L) :=
  not_sigmaComplete_of_projectionBands_trivial (projectionBand_trivial L)

/-- Corollary 5.5(2): the norm of the free lattice on a nontrivial
distributive lattice is not order continuous. -/
theorem not_orderContinuousNorm (L : Type u) [DistribLattice L] [Nontrivial L] :
    ¬ IsOrderContinuousNorm (FBL L) :=
  not_orderContinuous_of_projectionBands_trivial (projectionBand_trivial L)

/-- Corollary 5.5(3): the free lattice on a nontrivial distributive lattice has no atoms. -/
theorem no_atoms (L : Type u) [DistribLattice L] [Nontrivial L] :
    ∀ f : FBL L, ¬ IsVLAtom f :=
  no_atoms_of_projectionBands_trivial (projectionBand_trivial L)

/-- Corollary 5.6: the modulus of each canonical generator is a weak order
unit. This statement also holds for a one-element generating lattice. -/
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

/-- Separating-set condition in Theorem 6.1: a subset separates nonzero dual homomorphisms from
zero. -/
def Separating {L : Type u} [Lattice L] (S : Set L) : Prop :=
  ∀ φ : Dual L, φ ≠ zeroDual L → ∃ s ∈ S, φ.val s ≠ 0

/-- Theorem 6.1 (`thm:quasi-interior-fbl`): a quasi-interior point exists
exactly when a countable subset of `L` separates every nonzero character from zero. -/
theorem quasiInteriorPoint_iff (L : Type u) [DistribLattice L] [Nonempty L] :
    (∃ u : FBL L, QuasiInteriorPoint u) ↔
      ∃ S : Set L, S.Countable ∧ Separating S :=
  exists_quasiInterior_iff_countable_separating

/-- Series constructed in the converse proof of Theorem 6.1: the proposed quasi-interior point, with
indexing starting at zero. -/
def separatingSeries {L : Type u} [Lattice L] (s : ℕ → L) : FBL L :=
  ∑' n : ℕ, (2 : ℝ) ^ (-(n + 1 : ℤ)) • |delta (s n)|

/-- Series convergence in the converse proof of Theorem 6.1: the defining series is norm summable. -/
theorem summable_separatingSeries {L : Type u} [Lattice L] (s : ℕ → L) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (-(n + 1 : ℤ)) • |delta (s n)|) :=
  summable_generator_series s

/-- Quasi-interior point constructed in the converse proof of Theorem 6.1: the series associated
with a separating sequence is quasi-interior. -/
theorem separatingSeries_quasiInteriorPoint {L : Type u} [DistribLattice L]
    [Nonempty L] (s : ℕ → L) (h : Separating (Set.range s)) :
    QuasiInteriorPoint (separatingSeries s) := by
  apply quasiInterior_generator_series s
  intro φ hφ
  obtain ⟨x, ⟨n, rfl⟩, hn⟩ := h φ hφ
  exact ⟨n, hn⟩

/-- Truncation used in the converse proof of Theorem 6.1: symmetric clipping of `f` between `-n • u`
and `n • u`. For nonnegative `u`, the result belongs to the principal ideal generated by `u`. -/
def truncate {L : Type u} [Lattice L] (f u : FBL L) (n : ℕ) : FBL L :=
  (f ⊓ (n : ℝ) • u) ⊔ (-(n : ℝ) • u)

/-- The norm approximation needed to finish the converse of Theorem 6.1. -/
theorem truncate_tendsto_of_strictlyPositive {L : Type u} [DistribLattice L]
    [Nonempty L] (u : FBL L) (hu : 0 ≤ u)
    (hp : ∀ φ : Dual L, φ ≠ zeroDual L → 0 < repr u φ) (f : FBL L) :
    Filter.Tendsto (fun n => truncate f u n) Filter.atTop (nhds f) :=
  symmetric_truncation_tendsto u hu hp f

end FBLOverLattice
