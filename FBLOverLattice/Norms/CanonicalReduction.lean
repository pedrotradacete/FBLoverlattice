import FBLOverLattice.Representation.CanonicalRange

/-! The canonical distributive image preserves admissible-family norms. -/

noncomputable section

open scoped ENNReal

namespace FBLOverLattice

variable {L : Type*} [Lattice L] [Nonempty L]

/-- A scalar lattice map descends through the canonical distributive image. -/
def canonicalDualDescend (φ : Dual L) : Dual (CanonicalRange L) :=
  ⟨fun y => evalCLM φ y.val,
    (fun x y => (repr_isVecLatHom φ).map_sup' x.val y.val),
    (fun x y => (repr_isVecLatHom φ).map_inf' x.val y.val), by
      rintro ⟨y, x, rfl⟩
      change |repr (delta x) φ| ≤ 1
      rw [repr_delta]
      exact φ.property.2.2 x⟩

/-- Pullback along the surjection onto the canonical image. -/
def canonicalDualPullback (ψ : Dual (CanonicalRange L)) : Dual L :=
  ⟨fun x => ψ.val (canonicalRangeMap L x),
    (dualHom ψ).comp (canonicalRangeMap L) |>.map_sup',
    (dualHom ψ).comp (canonicalRangeMap L) |>.map_inf',
    fun x => ψ.property.2.2 (canonicalRangeMap L x)⟩

/-- Descending a character preserves its value on the image of each original lattice element. -/
@[simp] theorem canonicalDualDescend_apply_map (φ : Dual L) (x : L) :
    (canonicalDualDescend φ).val (canonicalRangeMap L x) = φ.val x :=
  repr_delta x φ

/-- Pullback recovers a character after descending it to the canonical image. -/
@[simp] theorem canonicalDualPullback_descend (φ : Dual L) :
    canonicalDualPullback (canonicalDualDescend φ) = φ := by
  apply Subtype.ext
  funext x
  exact canonicalDualDescend_apply_map φ x

/-- Descending an admissible family to the canonical image preserves its pointwise sum bound. -/
theorem admissible_canonicalDualDescend {n : ℕ} (φ : Fin n → Dual L)
    (hφ : Admissible φ) : Admissible (fun i => canonicalDualDescend (φ i)) := by
  rintro ⟨y, x, rfl⟩
  change ∑ i, |repr (delta x) (φ i)| ≤ 1
  simpa only [repr_delta] using hφ x

omit [Nonempty L] in
/-- Pullback along the canonical map preserves admissibility of finite character families. -/
theorem admissible_canonicalDualPullback {n : ℕ} (ψ : Fin n → Dual (CanonicalRange L))
    (hψ : Admissible ψ) : Admissible (fun i => canonicalDualPullback (ψ i)) :=
  fun x => hψ (canonicalRangeMap L x)

/-- Evaluation after the canonical lattice isometry is evaluation at the pulled-back character. -/
theorem repr_canonical_equivalence
    (E : BanachLatEquiv (FBL L) (FBL (CanonicalRange L)))
    (hE : ∀ x, E (delta x) = delta (canonicalRangeMap L x))
    (f : FBL L) (ψ : Dual (CanonicalRange L)) :
    repr (E f) ψ = repr f (canonicalDualPullback ψ) := by
  let S := E.toVecLatEquiv.toVecLatHom.toContinuousLinearMap
  have heq : (evalCLM ψ).comp S = evalCLM (canonicalDualPullback ψ) := by
    apply hom_ext
    · exact ((VecLatHom.ofIsVecLatHom (evalCLM ψ) (repr_isVecLatHom ψ)).comp
        E.toVecLatEquiv.toVecLatHom).isVecLatHom
    · exact repr_isVecLatHom _
    · intro x
      change repr (E (delta x)) ψ = repr (delta x) (canonicalDualPullback ψ)
      rw [hE, repr_delta, repr_delta]
      rfl
  exact DFunLike.congr_fun heq f

/-- The admissible-family norm is unchanged by passing to the canonical distributive image. -/
theorem freeENorm_canonical_equivalence
    (E : BanachLatEquiv (FBL L) (FBL (CanonicalRange L)))
    (hE : ∀ x, E (delta x) = delta (canonicalRangeMap L x))
    (f : FBL L) : freeENorm (repr (E f)) = freeENorm (repr f) := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun ψ => iSup_le fun hψ => ?_
    have heq : (fun i => repr (E f) (ψ i)) =
        fun i => repr f (canonicalDualPullback (ψ i)) :=
      funext fun i => repr_canonical_equivalence E hE f (ψ i)
    simp_rw [show ∀ i, repr (E f) (ψ i) = repr f (canonicalDualPullback (ψ i)) from
      congrFun heq]
    exact le_iSup_of_le n (le_iSup_of_le (fun i => canonicalDualPullback (ψ i))
      (le_iSup_of_le (admissible_canonicalDualPullback ψ hψ) le_rfl))
  · refine iSup_le fun n => iSup_le fun φ => iSup_le fun hφ => ?_
    have heq (i : Fin n) : repr f (φ i) = repr (E f) (canonicalDualDescend (φ i)) := by
      rw [repr_canonical_equivalence E hE, canonicalDualPullback_descend]
    simp_rw [heq]
    exact le_iSup_of_le n (le_iSup_of_le (fun i => canonicalDualDescend (φ i))
      (le_iSup_of_le (admissible_canonicalDualDescend φ hφ) le_rfl))

/-- An exact norm identity for the distributive image supplies it for the original lattice. -/
theorem norm_eq_freeNorm_of_canonical_range
    (h : ∀ g : FBL (CanonicalRange L), ‖g‖ = freeNorm (repr g)) (f : FBL L) :
    ‖f‖ = freeNorm (repr f) := by
  obtain ⟨E, hE⟩ := exists_canonical_range_equivalence L
  calc
    ‖f‖ = ‖E f‖ := (E.toLinearIsometryEquiv.norm_map f).symm
    _ = freeNorm (repr (E f)) := h (E f)
    _ = freeNorm (repr f) := congrArg ENNReal.toReal (freeENorm_canonical_equivalence E hE f)

end FBLOverLattice
