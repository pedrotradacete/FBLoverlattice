import FBLOverLattice.Representation.Core

/-! The canonical distributive image, independently of the exact norm formula. -/

noncomputable section
namespace FBLOverLattice

/-- The distributive lattice consisting of the canonical generators inside `FBL L`. -/
abbrev CanonicalRange (L : Type*) [Lattice L] :=
  Sublattice.LatticeHom.range (delta : LatticeHom L (FBL L))

/-- A nonempty generating lattice has a nonempty canonical image. -/
instance canonicalRangeNonempty (L : Type*) [Lattice L] [Nonempty L] :
    Nonempty (CanonicalRange L) := by
  obtain ⟨x⟩ := ‹Nonempty L›
  exact ⟨⟨delta x, x, rfl⟩⟩

/-- The canonical generating map with its codomain restricted to its image. -/
def canonicalRangeMap (L : Type*) [Lattice L] : LatticeHom L (CanonicalRange L) where
  toFun x := ⟨delta x, x, rfl⟩
  map_sup' x y := Subtype.ext (map_sup delta x y)
  map_inf' x y := Subtype.ext (map_inf delta x y)

/-- Inclusion of the canonical image as a sublattice of the free Banach lattice. -/
def canonicalRangeInclusion (L : Type*) [Lattice L] : LatticeHom (CanonicalRange L) (FBL L) where
  toFun := Subtype.val
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

/-- Composition of continuous linear lattice homomorphisms preserves the lattice operations. -/
private theorem comp_lat_hom
    {X Y Z : Type*}
    [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [BanachLattice X]
    [NormedAddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [BanachLattice Y]
    [NormedAddCommGroup Z] [Lattice Z] [IsOrderedAddMonoid Z] [BanachLattice Z]
    (S : Y →L[ℝ] Z) (T : X →L[ℝ] Y)
    (hS : IsVecLatHom S) (hT : IsVecLatHom T) : IsVecLatHom (S.comp T) :=
  ((VecLatHom.ofIsVecLatHom S hS).comp (VecLatHom.ofIsVecLatHom T hT)).isVecLatHom

set_option maxHeartbeats 800000 in
/-- The two universal properties give a lattice isometry between the free lattices
on `L` and on its canonical image, with the expected action on generators. -/
theorem exists_canonical_range_equivalence (L : Type*) [Lattice L] [Nonempty L] :
    ∃ E : BanachLatEquiv (FBL L) (FBL (CanonicalRange L)),
      ∀ x, E (delta x) = delta (canonicalRangeMap L x) := by
  let Q := canonicalRangeMap L
  let T := canonicalRangeInclusion L
  have hT : IsBoundedMap T := by
    refine ⟨1, ?_⟩
    rintro ⟨y, x, rfl⟩
    exact norm_delta_le_one x
  let hQ : IsBoundedMap (delta.comp Q) := ⟨1, fun x => norm_delta_le_one (Q x)⟩
  let S := lift (delta.comp Q) hQ
  let U := lift T hT
  have hS : IsVecLatHom S := lift_isVecLatHom _ _
  have hU : IsVecLatHom U := lift_isVecLatHom _ _
  have hSdelta (x : L) : S (delta x) = delta (Q x) := lift_delta _ _ x
  have hleft : U.comp S = ContinuousLinearMap.id ℝ (FBL L) := by
    refine hom_ext (L := L) _ _ (comp_lat_hom _ _ hU hS) VecLatHom.id.isVecLatHom ?_
    intro x
    exact (congrArg U (hSdelta x)).trans (lift_delta T hT (Q x))
  have hQsurj : Function.Surjective Q := by
    rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  have hright : S.comp U = ContinuousLinearMap.id ℝ (FBL (CanonicalRange L)) := by
    refine hom_ext (L := CanonicalRange L) _ _ (comp_lat_hom _ _ hS hU) VecLatHom.id.isVecLatHom ?_
    intro y
    let x : L := (hQsurj y).choose
    have hQx : Q x = y := (hQsurj y).choose_spec
    have hx : delta x = T y := congrArg Subtype.val hQx
    change S (U (delta y)) = delta y
    calc
      S (U (delta y)) = S (T y) := congrArg S (lift_delta T hT y)
      _ = S (delta x) := congrArg S hx.symm
      _ = delta (Q x) := hSdelta x
      _ = delta y := congrArg delta hQx
  have hSnorm : ‖S‖ ≤ 1 :=
    (norm_lift _ _).trans_le (ciSup_le fun x => norm_delta_le_one (Q x))
  have hUnorm : ‖U‖ ≤ 1 := by
    have hn : ‖U‖ = ⨆ y, ‖T y‖ := norm_lift T hT
    rw [hn]
    apply ciSup_le
    rintro ⟨y, x, rfl⟩
    exact norm_delta_le_one x
  let E : BanachLatEquiv (FBL L) (FBL (CanonicalRange L)) := {
    toFun := S
    invFun := U
    left_inv := DFunLike.congr_fun hleft
    right_inv := DFunLike.congr_fun hright
    map_add' := S.map_add
    map_smul' := S.map_smul
    norm_map' := fun f => by
      change ‖S f‖ = ‖f‖
      apply le_antisymm
      · simpa only [one_mul] using S.le_of_opNorm_le hSnorm f
      · have h := U.le_of_opNorm_le hUnorm (S f)
        simpa only [← ContinuousLinearMap.comp_apply, hleft, ContinuousLinearMap.id_apply,
          one_mul] using h
    map_sup' := hS.map_sup'
    map_inf' := hS.map_inf' }
  exact ⟨E, hSdelta⟩

end FBLOverLattice
