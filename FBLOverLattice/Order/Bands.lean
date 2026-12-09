import FBLOverLattice.Representation.EndpointBounds
import BanLat.Substructures.Band.BandProjection.Basic
import BanLat.Atom
import BanLat.OrderContinuous.Basic

/-! # Projection bands and connected scalar representations -/

noncomputable section
namespace FBLOverLattice

/-- Topological criterion used to prove Theorem 5.4: preconnectedness of the nonzero scalar
characters rules out proper nonzero projection bands, since the two band components would
separate this character space. Lemma 5.2 supplies this hypothesis for a nontrivial distributive
lattice. -/
theorem projectionBand_trivial_of_preconnected {L : Type*} [Lattice L] [Nonempty L]
    (hc : IsPreconnected {φ : Dual L | φ ≠ zeroDual L}) (B : ProjectionBand (FBL L)) :
    (B : Set (FBL L)) = {0} ∨ (B : Set (FBL L)) = Set.univ := by
  let U (S : Set (FBL L)) : Set (Dual L) := {φ | ∃ f ∈ S, repr f φ ≠ 0}
  have hopen (S : Set (FBL L)) : IsOpen (U S) := by
    have h : U S = ⋃ f ∈ S, {φ | repr f φ ≠ 0} := by ext φ; simp [U]
    rw [h]
    exact isOpen_iUnion fun f => isOpen_iUnion fun _ =>
      isOpen_ne_fun (continuous_repr f) continuous_const
  have hdis : Disjoint (U (B : Set (FBL L)))
      (U (disjointComplement (B : Set (FBL L)))) := by
    apply Set.disjoint_left.mpr
    rintro φ ⟨f, hf, hfφ⟩ ⟨g, hg, hgφ⟩
    have hd := congrArg (fun h : FBL L => repr h φ) (hg f hf)
    change repr (|g| ⊓ |f|) φ = repr 0 φ at hd
    simp only [repr_inf, repr_abs, repr_zero] at hd
    have hpos := lt_min (abs_pos.mpr hgφ) (abs_pos.mpr hfφ)
    rw [hd] at hpos
    exact (lt_irrefl 0) hpos
  have hcover : {φ : Dual L | φ ≠ zeroDual L} ⊆
      U (B : Set (FBL L)) ∪ U (disjointComplement (B : Set (FBL L))) := by
    intro φ hφ
    have hx : ∃ x, φ.val x ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ (Subtype.ext (funext h))
    obtain ⟨x, hx⟩ := hx
    obtain ⟨f, g, hf, hg, hfg⟩ := B.decomposition (delta x)
    have hv := congrArg (fun h : FBL L => repr h φ) hfg
    simp only [repr_delta, repr_add] at hv
    by_cases hfv : repr f φ = 0
    · right
      refine ⟨g, hg, ?_⟩
      intro hgv
      rw [hfv, hgv, add_zero] at hv
      exact hx hv
    · exact Or.inl ⟨f, hf, hfv⟩
  have hzero (S : Set (FBL L)) (hS : ∀ φ ≠ zeroDual L, φ ∉ U S) :
      ∀ f ∈ S, f = 0 := by
    intro f hf
    apply repr_injective
    funext φ
    rw [repr_zero]
    by_cases hφ : φ = zeroDual L
    · rw [hφ, repr_zeroDual]
    · by_contra h
      exact hS φ hφ ⟨f, hf, h⟩
  rcases hc.subset_or_subset (hopen _) (hopen _) hdis hcover with hU | hV
  · have hcomp := hzero (disjointComplement (B : Set (FBL L)))
      (fun φ hφ hφV => Set.disjoint_left.mp hdis (hU hφ) hφV)
    right
    apply Set.eq_univ_of_forall
    intro f
    obtain ⟨g, h, hg, hh, hsum⟩ := B.decomposition f
    rw [hcomp h hh, add_zero] at hsum
    exact hsum ▸ hg
  · have hB := hzero (B : Set (FBL L))
      (fun φ hφ hφU => Set.disjoint_left.mp hdis hφU (hV hφ))
    left
    apply Set.Subset.antisymm
    · intro f hf
      exact hB f hf
    · rintro _ rfl
      exact B.toBand.toOrderIdeal.toSubmodule.zero_mem

/-- The positive and negative parts of a canonical generator give disjoint nonzero
positive elements, as detected by the constant characters of opposite signs. -/
theorem exists_disjoint_nonzero_positive {L : Type*} [Lattice L] [Nonempty L] :
    ∃ a b : FBL L, 0 ≤ a ∧ 0 ≤ b ∧ a ≠ 0 ∧ b ≠ 0 ∧ IsVLDisjoint a b := by
  let x := Classical.choice ‹Nonempty L›
  refine ⟨(delta x)⁺, (delta x)⁻, posPart_nonneg _, negPart_nonneg _, ?_, ?_,
    isVLDisjoint_posPart_negPart _⟩
  · intro h
    have he := congrArg (fun f : FBL L => repr f (constantDual L 1 (by norm_num))) h
    simp only [posPart_def, repr_sup, repr_delta, repr_zero] at he
    change max (1 : ℝ) 0 = 0 at he
    norm_num at he
  · intro h
    have he := congrArg (fun f : FBL L => repr f (constantDual L (-1) (by norm_num))) h
    simp only [negPart_def, repr_sup, repr_neg, repr_delta, repr_zero] at he
    change max (-(-1 : ℝ)) 0 = 0 at he
    norm_num at he

/-- A nonzero element disjoint from another nonzero element generates a band
that is neither zero nor the whole vector lattice. -/
theorem principalBand_not_trivial_of_disjoint {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [VectorLattice X] {a b : X}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : IsVLDisjoint a b) :
    ¬ ((Band.generated ({a} : Set X) : Set X) = {0} ∨
      (Band.generated ({a} : Set X) : Set X) = Set.univ) := by
  intro h
  have haB : a ∈ (Band.generated ({a} : Set X) : Set X) := Band.subset_generated _ (Set.mem_singleton _)
  rcases h with hzero | hall
  · rw [hzero] at haB
    exact ha haB
  · have hsub : (Band.generated ({a} : Set X) : Set X) ⊆
        disjointComplement ({b} : Set X) :=
      Band.generated_le (B := Band.disjointComplement ({b} : Set X)) (by
        rintro _ rfl _ rfl
        exact hd)
    have hbB : b ∈ (Band.generated ({a} : Set X) : Set X) := by rw [hall]; trivial
    have hbb := hsub hbB b (Set.mem_singleton _)
    have hz : |b| = 0 := by simpa only [IsVLDisjoint, inf_idem] using hbb
    exact hb ((abs_eq_zero_iff_zero b).mp hz)

section Corollaries
variable {L : Type*} [Lattice L] [Nonempty L]
    (hP : ∀ B : ProjectionBand (FBL L),
      (B : Set (FBL L)) = {0} ∨ (B : Set (FBL L)) = Set.univ)
include hP

/-- Corollary 5.5(1), assuming the projection-band conclusion of Theorem 5.4: if all projection
bands are trivial, the free lattice cannot be Dedekind sigma-complete: its nontrivial principal
band would otherwise be a projection band. -/
theorem not_sigmaComplete_of_projectionBands_trivial :
    ¬ (∀ A : Set (FBL L), A.Countable → A.Nonempty → BddAbove A → ∃ x, IsLUB A x) := by
  intro hcomplete
  obtain ⟨a, b, ha, _, hane, hbne, hd⟩ := exists_disjoint_nonzero_positive (L := L)
  have hproj : ∃ P : ProjectionBand (FBL L),
      (P : Set (FBL L)) = (Band.generated ({a} : Set (FBL L)) : Set (FBL L)) := by
    apply (ProjectionBand.principalBand_projectionBand_iff_isLUB_range ha).mpr
    intro x _
    apply hcomplete _ (Set.countable_range _) (Set.range_nonempty _)
    exact ⟨x, by rintro _ ⟨n, rfl⟩; exact inf_le_left⟩
  obtain ⟨P, hPB⟩ := hproj
  have ht := hP P
  rw [hPB] at ht
  exact principalBand_not_trivial_of_disjoint hane hbne hd ht

/-- Corollary 5.5(2), assuming the projection-band conclusion of Theorem 5.4: triviality of all
projection bands rules out an order-continuous norm, since order continuity would give the order
completeness excluded above. -/
theorem not_orderContinuous_of_projectionBands_trivial : ¬ IsOrderContinuousNorm (FBL L) := by
  intro h
  letI : IsOrderContinuousNorm (FBL L) := h
  letI : ConditionallyCompleteLattice (FBL L) :=
    BanachLattice.conditionallyCompleteLatticeOfIsOrderContinuousNorm
  apply not_sigmaComplete_of_projectionBands_trivial hP
  intro A _ hne hb
  exact ⟨sSup A, isLUB_csSup hne hb⟩

/-- Corollary 5.5(3), assuming the projection-band conclusion of Theorem 5.4: if all projection
bands are trivial, the free lattice has no atoms: an atomic principal band would force the whole
space to be one-dimensional. -/
theorem no_atoms_of_projectionBands_trivial (a : FBL L) : ¬ IsVLAtom a := by
  intro ha
  obtain ⟨P, hPband⟩ := exists_projectionBand_principalBand_of_isVLAtom ha
  rcases hP P with hzero | hall
  · have hmem : a ∈ (Band.generated ({a} : Set (FBL L)) : Set (FBL L)) :=
      Band.subset_generated _ (Set.mem_singleton _)
    rw [← hPband, hzero] at hmem
    exact ha.ne_zero hmem
  · let x := Classical.choice ‹Nonempty L›
    have hmem : delta x ∈ (Band.generated ({a} : Set (FBL L)) : Set (FBL L)) := by
      rw [← hPband, hall]
      trivial
    rw [principalBand_eq_smul_of_isVLAtom ha] at hmem
    obtain ⟨c, hc⟩ := hmem
    let φ := constantDual L 1 (by norm_num)
    let ψ := constantDual L (-1) (by norm_num)
    have hp : 0 ≤ repr a φ := by
      have h := (le_iff_repr_le _ _).mp ha.pos.le φ
      simpa only [repr_zero] using h
    have hn : 0 ≤ repr a ψ := by
      have h := (le_iff_repr_le _ _).mp ha.pos.le ψ
      simpa only [repr_zero] using h
    have hcp := congrArg (fun f : FBL L => repr f φ) hc
    have hcn := congrArg (fun f : FBL L => repr f ψ) hc
    simp only [repr_delta, repr_smul] at hcp hcn
    change (1 : ℝ) = c * repr a φ at hcp
    change (-1 : ℝ) = c * repr a ψ at hcn
    have hcpos : 0 < c := by nlinarith
    have := mul_nonneg hcpos.le hn
    linarith

end Corollaries
end FBLOverLattice
