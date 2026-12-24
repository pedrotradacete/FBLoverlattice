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

/-- Existence of a minimum and a maximum. -/
def HasEndpoints (L : Type u) [PartialOrder L] : Prop :=
  ∃ a b : L, ∀ x : L, a ≤ x ∧ x ≤ b

/-- `|delta a| ⊔ |delta b|` in `FBL L`. -/
def endpointUnit {L : Type u} [Lattice L] (a b : L) : FBL L :=
  |delta a| ⊔ |delta b|

/-- The compact boundary `K_L={φ : Dual L // max |φ.val a| |φ.val b| = 1}` associated with `a` and `b`. -/
def Boundary {L : Type u} [Lattice L] (a b : L) :=
  {φ : Dual L // max |φ.val a| |φ.val b| = 1}

/-- The endpoint boundary `K_L` carries the subspace topology of `Dual L` (product topology). -/
instance {L : Type u} [Lattice L] (a b : L) : TopologicalSpace (Boundary a b) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- The endpoint boundary `K_L` is Hausdorff as a subspace of the product `R^L`. -/
instance {L : Type u} [Lattice L] (a b : L) : T2Space (Boundary a b) :=
  inferInstanceAs (T2Space (Subtype _))

/-- The endpoint boundary `K_L` is compact. -/
instance boundaryCompactSpace {L : Type u} [Lattice L] (a b : L) :
    CompactSpace (Boundary a b) where
  isCompact_univ := by
    have hc : Continuous (fun φ : Dual L => max |φ.val a| |φ.val b|) :=
      (((continuous_apply a).comp continuous_subtype_val).abs.max
        ((continuous_apply b).comp continuous_subtype_val).abs)
    exact isCompact_iff_isCompact_univ.mp (IsClosed.isCompact (X := Dual L)
      (isClosed_eq hc continuous_const))

/-- The restriction of `f : FBL L` to a continuous function on `K_L`. -/
def boundaryRestriction {L : Type u} [Lattice L] [Nonempty L] (a b : L)
    (f : FBL L) : C(Boundary a b, ℝ) :=
  (asContinuousFunction f).comp ⟨Subtype.val, continuous_subtype_val⟩

/-- If `a` and `b` are the endpoints of the lattice, then the element `|delta a| ⊔ |delta b|` is a
strong unit. -/
theorem endpointUnit_strong {L : Type u} [DistribLattice L] [Nonempty L]
    (a b : L) (ha : ∀ x, a ≤ x) (hb : ∀ x, x ≤ b) :
    StrongOrderUnit (endpointUnit a b) := by
  refine ⟨(abs_nonneg (delta a)).trans le_sup_left, fun f => ⟨‖f‖, norm_nonneg f, ?_⟩⟩
  apply (le_iff_repr_le _ _).mpr
  intro φ
  simpa only [endpointUnit, repr_abs, repr_smul, repr_sup, repr_delta] using
    abs_repr_le_norm_mul_endpoints a b ha hb f φ

/-- If `a` and `b` are the endpoints of the lattice, then `FBL L` the map sending `f` to its
restriction on `K_L` is a lattice isomorphism with `C(K_L, ℝ)`. -/
theorem boundary_representation {L : Type u} [DistribLattice L] [Nonempty L]
    (a b : L) (ha : ∀ x, a ≤ x) (hb : ∀ x, x ≤ b) :
    ∃ e : FBL L ≃L[ℝ] C(Boundary a b, ℝ),
      IsVecLatHom (e : FBL L → C(Boundary a b, ℝ)) ∧
      ∀ f, e f = boundaryRestriction a b f := by
  let : CompactSpace {φ : Dual L // max |φ.val a| |φ.val b| = 1} :=
    inferInstanceAs (CompactSpace (Boundary a b))
  obtain ⟨e, he, heval⟩ := endpoint_boundary_representation a b ha hb
  exact ⟨e, he, fun f => ContinuousMap.ext (heval f)⟩

/-- If `y` is not below `x`, a nonnegative
bounded lattice homomorphism takes value zero at `x` and one at `y`. -/
theorem strong_separation {L : Type u} [DistribLattice L]
    (x y : L) (h : ¬ y ≤ x) :
    ∃ φ : Dual L, φ.val x = 0 ∧ φ.val y = 1 ∧ ∀ z, 0 ≤ φ.val z := by
  obtain ⟨φ, hx, hy, hφ⟩ := exists_separating_latticeHom x y h
  exact ⟨⟨φ, map_sup φ, map_inf φ, fun z =>
    (abs_of_nonneg (hφ z).1).trans_le (hφ z).2⟩, hx, hy, fun z => (hφ z).1⟩

/-- The free Banach lattice has a strong order
unit exactly when the generating distributive lattice has a minimum and a maximum. -/
theorem strongUnit_iff_endpoints (L : Type u) [DistribLattice L] [Nonempty L] :
    (∃ f : FBL L, StrongOrderUnit f) ↔ HasEndpoints L := by
  constructor
  · rintro ⟨f, hf⟩
    exact strongOrderUnit_has_endpoints f hf
  · rintro ⟨a, b, h⟩
    exact ⟨endpointUnit a b, endpointUnit_strong a b (fun x => (h x).1) (fun x => (h x).2)⟩

/-- `FBL L` has the strong Nakano property exactly when the generating lattice `L` has endpoints. -/
theorem strongNakano_iff_endpoints (L : Type u) [DistribLattice L] [Nonempty L] :
    PaperStrongNakano (FBL L) ↔ HasEndpoints L := by
  constructor
  · intro h
    obtain ⟨e, _⟩ := exists_AM_representation L
    exact (strongUnit_iff_endpoints L).mp (strongUnit_of_nakano_of_equiv_AM e h)
  · intro h
    obtain ⟨e, he⟩ := (strongUnit_iff_endpoints L).mpr h
    exact paperStrongNakano_of_strongOrderUnit e he

/-- The density character of the free lattice `FBL L` on
a nonempty distributive lattice is `max aleph0 |L|`. -/
theorem density_FBL (L : Type u) [DistribLattice L] [Nonempty L] :
    densityCharacter (FBL L) = max Cardinal.aleph0 (Cardinal.mk L) :=
  density_FBL_eq L

/-- `1 ≤ ‖delta x - delta y‖` for distinct elements `x` and `y` in `L`. -/
theorem generators_separated {L : Type u} [DistribLattice L] (x y : L) (h : x ≠ y) :
    1 ≤ ‖delta x - delta y‖ :=
  delta_separation x y h

/-- The free Banach lattice `FBL L` is separable exactly when its nonempty
distributive generating lattice is countable. -/
theorem separable_iff_countable (L : Type u) [DistribLattice L] [Nonempty L] :
    SeparableSpace (FBL L) ↔ Countable L := by
  rw [separableSpace_iff_densityCharacter_le_aleph0, density_FBL, max_le_iff]
  simp only [le_refl, true_and, Cardinal.mk_le_aleph0_iff]

/-- The density character of the
interval in `FBL L` between `delta a` and `delta b` lies between `max aleph0 |[a, b]|`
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

/-- Endpoints in the generating lattice `L` make the vector sublattice `FVL L` order dense in `FBL L`. -/
theorem orderDense_FVL_of_endpoints (L : Type u) [DistribLattice L] [Nonempty L]
    (h : HasEndpoints L) : (FVL L).IsOrderDense := by
  obtain ⟨a, b, hab⟩ := h
  intro f hfpos
  obtain ⟨A, _, hf⟩ := countable_support f
  exact exists_FVL_pos_below_of_supported_between A a b
    (fun x _ => (hab x).1) (fun x _ => (hab x).2) f hf hfpos

/-- Every countable subset of `L` has a common lower and upper bound. -/
def CountablyOrderBounded (L : Type u) [PartialOrder L] : Prop :=
  ∀ A : Set L, A.Countable → ∃ a b : L, ∀ x ∈ A, a ≤ x ∧ x ≤ b

/-- If every countable subset of `L` is order bounded, then the vector sublattice `FVL L` is
order dense in `FBL L`. -/
theorem orderDense_FVL_of_countablyOrderBounded (L : Type u)
    [DistribLattice L] [Nonempty L] (h : CountablyOrderBounded L) :
    (FVL L).IsOrderDense := by
  intro f hfpos
  obtain ⟨A, hA, hf⟩ := countable_support f
  obtain ⟨a, b, hab⟩ := h A hA
  exact exists_FVL_pos_below_of_supported_between A a b
    (fun x hx => (hab x hx).1) (fun x hx => (hab x hx).2) f hf hfpos

/-- If `L` is a linearly ordered lattice and the vector sublattice `FVL L` is order dense in
`FBL L`, then every countable subset of `L` is order bounded. -/
theorem countablyOrderBounded_of_orderDense_FVL (L : Type u)
    [LinearOrder L] [Nonempty L] (h : (FVL L).IsOrderDense) :
    CountablyOrderBounded L := by
  intro A hA
  obtain ⟨a, ha⟩ := countable_bddBelow_of_orderDense_FVL h A hA
  obtain ⟨b, hb⟩ := countable_bddAbove_of_orderDense_FVL h A hA
  exact ⟨a, b, fun x hx => ⟨ha hx, hb hx⟩⟩

/-- The cozero set of a function `{x : X | f x ≠ 0}`. -/
def cozero {X : Type v} (f : X → ℝ) : Set X := {x | f x ≠ 0}

/-- The union of the cozero sets `{x | ∃ f ∈ W, f x ≠ 0}` of a family `W : Set (X → ℝ)`. -/
def familyCozero {X : Type v} (W : Set (X → ℝ)) : Set X :=
  {x | ∃ f ∈ W, f x ≠ 0}

/--The union of the cozero sets of the generators in `FBL L` is exactly the
nonzero elements of `Dual L`. -/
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

/-- The free lattice on a nontrivial
distributive lattice has no projection bands other than zero and the whole space. -/
theorem projectionBand_trivial (L : Type u) [DistribLattice L] [Nontrivial L]
    (B : ProjectionBand (FBL L)) :
    (B : Set (FBL L)) = {0} ∨ (B : Set (FBL L)) = Set.univ :=
  projectionBand_trivial_of_preconnected (punctured_dual_pathConnected L).isConnected.isPreconnected B

/-- Dedekind sigma-completeness as a property of a partially ordered set. -/
def IsDedekindSigmaComplete (X : Type u) [PartialOrder X] : Prop :=
  ∀ A : Set X, A.Countable → A.Nonempty → BddAbove A → ∃ x, IsLUB A x

/-- The free lattice on a nontrivial distributive lattice
is not Dedekind sigma-complete. -/
theorem not_dedekindSigmaComplete (L : Type u) [DistribLattice L] [Nontrivial L] :
    ¬ IsDedekindSigmaComplete (FBL L) :=
  not_sigmaComplete_of_projectionBands_trivial (projectionBand_trivial L)

/-- The norm of the free lattice generated by a nontrivial
distributive lattice is not order continuous. -/
theorem not_orderContinuousNorm (L : Type u) [DistribLattice L] [Nontrivial L] :
    ¬ IsOrderContinuousNorm (FBL L) :=
  not_orderContinuous_of_projectionBands_trivial (projectionBand_trivial L)

/-- The free lattice generated by a nontrivial distributive lattice has no atoms. -/
theorem no_atoms (L : Type u) [DistribLattice L] [Nontrivial L] :
    ∀ f : FBL L, ¬ IsVLAtom f :=
  no_atoms_of_projectionBands_trivial (projectionBand_trivial L)

/-- The modulus of each canonical generator is a weak order unit in `FBL L`. -/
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

/-- The subset `S : Set L` separates nonzero dual homomorphisms from zero. -/
def Separating {L : Type u} [Lattice L] (S : Set L) : Prop :=
  ∀ φ : Dual L, φ ≠ zeroDual L → ∃ s ∈ S, φ.val s ≠ 0

/-- `FBL L` has a quasi-interior point exactly when there is a countable subset of `L` separating
every nonzero element in `Dual L` from zero. -/
theorem quasiInteriorPoint_iff (L : Type u) [DistribLattice L] [Nonempty L] :
    (∃ u : FBL L, QuasiInteriorPoint u) ↔
      ∃ S : Set L, S.Countable ∧ Separating S :=
  exists_quasiInterior_iff_countable_separating

/-- The series `∑' n : ℕ, (2 : ℝ) ^ (-(n + 1 : ℤ)) • |delta (s n)|` in `FBL L` associated with
`s : ℕ → L`. -/
def separatingSeries {L : Type u} [Lattice L] (s : ℕ → L) : FBL L :=
  ∑' n : ℕ, (2 : ℝ) ^ (-(n + 1 : ℤ)) • |delta (s n)|

/-- The series `∑' n : ℕ, (2 : ℝ) ^ (-(n + 1 : ℤ)) • |delta (s n)|` is norm summable in `FBL L`. -/
theorem summable_separatingSeries {L : Type u} [Lattice L] (s : ℕ → L) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (-(n + 1 : ℤ)) • |delta (s n)|) :=
  summable_generator_series s

/-- If `s : ℕ → L` is a separating sequence, then the series `∑' n : ℕ, (2 : ℝ) ^ (-(n + 1 : ℤ)) • |delta (s n)|`
associated with `s` is a quasi-interior point of `FBL L`. -/
theorem separatingSeries_quasiInteriorPoint {L : Type u} [DistribLattice L]
    [Nonempty L] (s : ℕ → L) (h : Separating (Set.range s)) :
    QuasiInteriorPoint (separatingSeries s) := by
  apply quasiInterior_generator_series s
  intro φ hφ
  obtain ⟨x, ⟨n, rfl⟩, hn⟩ := h φ hφ
  exact ⟨n, hn⟩

/-- Symmetric clipping of `f` between `-n • u` and `n • u`. -/
def truncate {L : Type u} [Lattice L] (f u : FBL L) (n : ℕ) : FBL L :=
  (f ⊓ (n : ℝ) • u) ⊔ (-(n : ℝ) • u)

/-- The norm convergence of the symmetric truncation `(f ⊓ (n : ℝ) • u) ⊔ (-(n : ℝ) • u)` to `f`. -/
theorem truncate_tendsto_of_strictlyPositive {L : Type u} [DistribLattice L]
    [Nonempty L] (u : FBL L) (hu : 0 ≤ u)
    (hp : ∀ φ : Dual L, φ ≠ zeroDual L → 0 < repr u φ) (f : FBL L) :
    Filter.Tendsto (fun n => truncate f u n) Filter.atTop (nhds f) :=
  symmetric_truncation_tendsto u hu hp f

end FBLOverLattice
