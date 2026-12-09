import FBLOverLattice.Representation.NormEquivalence

/-! # The canonical lattice isometry for opposite generating lattices -/

noncomputable section
universe u
namespace FBLOverLattice

/-- Lemma 8.1 (`lem:dual-correspondence`): negation identifies the bounded
real lattice characters of `L` with those of its opposite order. -/
def oppositeDual (L : Type u) [Lattice L] : Dual L ≃ Dual (OrderDual L) where
  toFun φ := ⟨fun x => -φ.val x, by
    exact ⟨fun x y => (congrArg Neg.neg (φ.property.2.1 x y)).trans (neg_inf _ _),
      fun x y => (congrArg Neg.neg (φ.property.1 x y)).trans (neg_sup _ _),
      fun x => by simpa using φ.property.2.2 x⟩⟩
  invFun φ := ⟨fun x => -φ.val x, by
    exact ⟨fun x y => (congrArg Neg.neg (φ.property.2.1 x y)).trans (neg_inf _ _),
      fun x y => (congrArg Neg.neg (φ.property.1 x y)).trans (neg_sup _ _),
      fun x => by simpa using φ.property.2.2 x⟩⟩
  left_inv φ := Subtype.ext (funext fun x => neg_neg _)
  right_inv φ := Subtype.ext (funext fun x => neg_neg _)

/-- Lemma 8.1: the dual correspondence evaluates at an opposite-order
element as the negative of the original character value. -/
theorem oppositeDual_apply {L : Type u} [Lattice L] (φ : Dual L) (x : L) :
    (oppositeDual L φ).val (OrderDual.toDual x) = -φ.val x := rfl

/-- Generator map used to prove Proposition 8.2: the canonical generators for the order-dual
correspondence. -/
def oppositeGenerator (L : Type u) [Lattice L] : LatticeHom L (FBL (OrderDual L)) where
  toFun x := -delta (OrderDual.toDual x)
  map_sup' x y := (congrArg Neg.neg (map_inf delta (OrderDual.toDual x)
    (OrderDual.toDual y))).trans (neg_inf _ _)
  map_inf' x y := (congrArg Neg.neg (map_sup delta (OrderDual.toDual x)
    (OrderDual.toDual y))).trans (neg_sup _ _)

/-- Operator used to prove Proposition 8.2: the contractive extension underlying the order-dual
isometry. -/
def oppositeOperator (L : Type u) [Lattice L] [Nonempty L] :
    FBL L →L[ℝ] FBL (OrderDual L) :=
  lift (oppositeGenerator L) ⟨1, fun x => by
    change ‖-delta (OrderDual.toDual x)‖ ≤ 1
    simpa only [norm_neg] using norm_delta_le_one (OrderDual.toDual x)⟩

/-- Generator formula for the isometry in Proposition 8.2: the canonical operator to the
opposite-lattice free object sends each generator to the negative of the corresponding
opposite-order generator. -/
theorem oppositeOperator_delta {L : Type u} [Lattice L] [Nonempty L] (x : L) :
    oppositeOperator L (delta x) = -delta (OrderDual.toDual x) := lift_delta _ _ _

/-- Lattice-homomorphism step in the proof of Proposition 8.2: the operator associated with the
opposite order is a vector lattice homomorphism. -/
theorem oppositeOperator_isVecLatHom (L : Type u) [Lattice L] [Nonempty L] :
    IsVecLatHom (oppositeOperator L : FBL L → FBL (OrderDual L)) := lift_isVecLatHom _ _

/-- Contractivity step in the proof of Proposition 8.2: the opposite-order operator is contractive,
since its prescribed generator images have norm one. -/
theorem norm_oppositeOperator_le_one (L : Type u) [Lattice L] [Nonempty L] :
    ‖oppositeOperator L‖ ≤ 1 := by
  exact (norm_lift _ _).trans_le (ciSup_le fun x => by
    change ‖-delta (OrderDual.toDual x)‖ ≤ 1
    simpa only [norm_neg] using norm_delta_le_one (OrderDual.toDual x))

/-- Inverse identity in the proof of Proposition 8.2: applying the opposite-order construction twice
gives the identity operator on the original free Banach lattice. -/
theorem oppositeOperator_inverse (L : Type u) [Lattice L] [Nonempty L] :
    (oppositeOperator (OrderDual L)).comp (oppositeOperator L) =
      ContinuousLinearMap.id ℝ (FBL L) := by
  apply hom_ext _ _
    { map_add := map_add _
      map_smul := map_smul _
      map_sup' := fun x y => by
        simp only [ContinuousLinearMap.comp_apply,
          (oppositeOperator_isVecLatHom L).map_sup',
          (oppositeOperator_isVecLatHom (OrderDual L)).map_sup']
      map_inf' := fun x y => by
        simp only [ContinuousLinearMap.comp_apply,
          (oppositeOperator_isVecLatHom L).map_inf',
          (oppositeOperator_isVecLatHom (OrderDual L)).map_inf'] }
    (VecLatHom.id.isVecLatHom)
  intro x
  simp only [ContinuousLinearMap.comp_apply, oppositeOperator_delta, map_neg,
    neg_neg]
  rfl

set_option maxHeartbeats 800000 in
/-- Proposition 8.2 (`prop:dual-isometry`): the free Banach lattices on a
lattice and its opposite are lattice isometric. On represented functions the
isometry is precomposition with the inverse negation correspondence on characters. -/
theorem exists_opposite_isometry (L : Type u) [Lattice L] [Nonempty L] :
    ∃ e : BanachLatEquiv (FBL L) (FBL (OrderDual L)),
      ∀ f φ, repr (e f) φ = repr f ((oppositeDual L).symm φ) := by
  have hinv (f : FBL L) : oppositeOperator (OrderDual L) (oppositeOperator L f) = f :=
    congrArg (fun S : FBL L →L[ℝ] FBL L => S f) (oppositeOperator_inverse L)
  have hright (f : FBL (OrderDual L)) :
      oppositeOperator L (oppositeOperator (OrderDual L) f) = f :=
    congrArg (fun S : FBL (OrderDual L) →L[ℝ] FBL (OrderDual L) => S f)
      (oppositeOperator_inverse (OrderDual L))
  have hnorm (f : FBL L) : ‖oppositeOperator L f‖ = ‖f‖ := by
    apply le_antisymm
    · exact ((oppositeOperator L).le_opNorm f).trans <| by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (norm_oppositeOperator_le_one L) (norm_nonneg f)
    · calc
        ‖f‖ = ‖oppositeOperator (OrderDual L) (oppositeOperator L f)‖ := congrArg norm (hinv f).symm
        _ ≤ ‖oppositeOperator (OrderDual L)‖ * ‖oppositeOperator L f‖ :=
          (oppositeOperator (OrderDual L)).le_opNorm _
        _ ≤ ‖oppositeOperator L f‖ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (norm_oppositeOperator_le_one (OrderDual L)) (norm_nonneg _)
  let e : BanachLatEquiv (FBL L) (FBL (OrderDual L)) :=
    { toLinearEquiv :=
        { toLinearMap := (oppositeOperator L).toLinearMap
          invFun := oppositeOperator (OrderDual L)
          left_inv := hinv
          right_inv := hright }
      norm_map' := hnorm
      map_sup' := (oppositeOperator_isVecLatHom L).map_sup'
      map_inf' := (oppositeOperator_isVecLatHom L).map_inf' }
  refine ⟨e, ?_⟩
  intro f φ
  have hmaps : (evalCLM φ).comp (oppositeOperator L) =
      evalCLM ((oppositeDual L).symm φ) := by
    apply hom_ext _ _
      { map_add := map_add _
        map_smul := map_smul _
        map_sup' := fun x y => by
          simp only [ContinuousLinearMap.comp_apply,
            (oppositeOperator_isVecLatHom L).map_sup']
          exact (repr_isVecLatHom φ).map_sup' _ _
        map_inf' := fun x y => by
          simp only [ContinuousLinearMap.comp_apply,
            (oppositeOperator_isVecLatHom L).map_inf']
          exact (repr_isVecLatHom φ).map_inf' _ _ }
      (repr_isVecLatHom _)
    intro x
    change evalCLM φ (oppositeOperator L (delta x)) =
      evalCLM ((oppositeDual L).symm φ) (delta x)
    rw [oppositeOperator_delta, map_neg]
    change -repr (delta (OrderDual.toDual x)) φ =
      repr (delta x) ((oppositeDual L).symm φ)
    rw [repr_delta, repr_delta]
    rfl
  exact congrArg (fun S : FBL L →L[ℝ] ℝ => S f) hmaps

/-- Proposition 8.2: choose the canonical isometry from its existence theorem. -/
def oppositeIsometry (L : Type u) [Lattice L] [Nonempty L] :
    BanachLatEquiv (FBL L) (FBL (OrderDual L)) := (exists_opposite_isometry L).choose

end FBLOverLattice
