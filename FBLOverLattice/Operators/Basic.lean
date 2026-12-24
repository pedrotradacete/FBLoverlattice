import FBLOverLattice.Results.Structure
import FBLOverLattice.Operators.Opposite
import FBLOverLattice.Operators.Tietze

/-! # Induced and general operators, Sections 7 and 8 -/

noncomputable section
open scoped BigOperators

universe u v w
namespace FBLOverLattice

/-- Composition of vector lattice homomorphisms is a vector lattice homomorphism. -/
theorem continuousLinearMap_comp_isVecLatHom
    {X : Type*} {Y : Type*} {Z : Type*}
    [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [BanachLattice X]
    [NormedAddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [BanachLattice Y]
    [NormedAddCommGroup Z] [Lattice Z] [IsOrderedAddMonoid Z] [BanachLattice Z]
    (S : Y →L[ℝ] Z) (T : X →L[ℝ] Y)
    (hS : IsVecLatHom (S : Y → Z)) (hT : IsVecLatHom (T : X → Y)) :
    IsVecLatHom (S.comp T : X → Z) :=
  ((VecLatHom.ofIsVecLatHom S hS).comp (VecLatHom.ofIsVecLatHom T hT)).isVecLatHom

/-- Vector lattice homomorphisms on `FBL L` are determined by the free generators. -/
theorem continuousLinearMap_ext_delta {L : Type u} [Lattice L] [Nonempty L]
    {X : Type v} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [BanachLattice X] (S T : FBL L →L[ℝ] X)
    (hS : IsVecLatHom (S : FBL L → X)) (hT : IsVecLatHom (T : FBL L → X))
    (h : ∀ x, S (delta x) = T (delta x)) : S = T :=
  hom_ext S T hS hT h

section Induced
variable {L : Type u} {M : Type v} {N : Type w}
  [Lattice L] [Lattice M] [Lattice N] [Nonempty L]

/-- Pullback of scalar lattice homomorphisms for `T : LatticeHom L M` and `φ : Dual M`, `φ ∘ T : Dual L`. -/
def dualMap (T : LatticeHom L M) (φ : Dual M) : Dual L :=
  ⟨fun x => φ.val (T x), by
    exact ⟨fun x y => by dsimp; rw [map_sup, φ.property.1],
      fun x y => by dsimp; rw [map_inf, φ.property.2.1], fun x => φ.property.2.2 (T x)⟩⟩

/-- The induced extension of `T : LatticeHom L M` to a vector lattice homomorphism from `FBL L`
to `FBL M`, defined using the universal property. -/
def induced (T : LatticeHom L M) : FBL L →L[ℝ] FBL M :=
  lift (delta.comp T) ⟨1, fun x => norm_delta_le_one (T x)⟩

/-- The induced extension of `T : LatticeHom L M` is indeed a vector lattice homomorphism from `FBL L`
to `FBL M`. -/
theorem induced_isVecLatHom (T : LatticeHom L M) :
    IsVecLatHom (induced T : FBL L → FBL M) :=
  lift_isVecLatHom _ _

/-- The induced map extending `T : LatticeHom L M` to a map from `FBL L`
to `FBL M`bundled as a vector lattice homomorphism. -/
def inducedHom (T : LatticeHom L M) : VecLatHom (FBL L) (FBL M) :=
  VecLatHom.ofIsVecLatHom (induced T) (induced_isVecLatHom T)

/-- The induced extension of `T : LatticeHom L M` to a vector lattice homomorphism from `FBL L`
to `FBL M` agrees with the original map on generators. -/
theorem induced_delta (T : LatticeHom L M) (x : L) :
    induced T (delta x) = delta (T x) := lift_delta _ _ x

/-- The induced extension of `T : LatticeHom L M` to a vector lattice homomorphism from `FBL L`
to `FBL M` is contractive. -/
theorem norm_induced_le_one (T : LatticeHom L M) : ‖induced T‖ ≤ 1 := by
  exact (norm_lift _ _).trans_le (ciSup_le fun x => norm_delta_le_one (T x))

variable [Nonempty M]

/-- The induced extension of `T : LatticeHom L M` to a vector lattice homomorphism from `FBL L`
to `FBL M` acts on functions by precomposition with the pullback of scalar lattice homomorphisms
along the original lattice map. -/
theorem induced_repr (T : LatticeHom L M) (f : FBL L) (φ : Dual M) :
    repr (induced T f) φ = repr f (dualMap T φ) := by
  have h : (evalCLM φ).comp (induced T) = evalCLM (dualMap T φ) := by
    apply continuousLinearMap_ext_delta _ _
      (continuousLinearMap_comp_isVecLatHom _ _ (repr_isVecLatHom φ) (induced_isVecLatHom T))
      (repr_isVecLatHom _)
    intro x
    change repr (induced T (delta x)) φ = repr (delta x) (dualMap T φ)
    rw [induced_delta, repr_delta, repr_delta]
    rfl
  exact congrArg (fun S : FBL L →L[ℝ] ℝ => S f) h

/-- The induced extension to a vector lattice homomorphism between free Banach lattices of a
composition of lattice homomorphisms is the composition of the induced extensions. -/
theorem induced_comp (T : LatticeHom L M) (S : LatticeHom M N) :
    induced (S.comp T) = (induced S).comp (induced T) := by
  apply continuousLinearMap_ext_delta _ _ (induced_isVecLatHom _)
    (continuousLinearMap_comp_isVecLatHom _ _ (induced_isVecLatHom S) (induced_isVecLatHom T))
  intro x
  simp only [ContinuousLinearMap.comp_apply, induced_delta]
  rfl

/-- The induced extension of the identity on `L` is the identity on `FBL L`. -/
theorem induced_id : induced (LatticeHom.id L) = ContinuousLinearMap.id ℝ (FBL L) := by
  apply continuousLinearMap_ext_delta _ _ (induced_isVecLatHom _) VecLatHom.id.isVecLatHom
  intro x
  exact induced_delta _ x

/-- A surjective lattice homomorphism induces a
surjective vector lattice homomorphism between the free Banach lattices. -/
theorem induced_surjective (T : LatticeHom L M) (hT : Function.Surjective T) :
    Function.Surjective (induced T) := by
  classical
  let J := OrderIdeal.ofKerVecLatHom (inducedHom T)
  have hJ : IsClosed (J : Set (FBL L)) := (induced T).isClosed_ker
  let : NormedAddCommGroup (FBL L ⧸ J.toSubmodule) := J.quotientNormedAddCommGroup hJ
  let : BanachLattice (FBL L ⧸ J.toSubmodule) := J.quotientBanachLattice hJ
  let Q := J.mkQVecLatHom
  let S := J.liftQVecLatHom (inducedHom T) le_rfl
  have hS : Function.Injective S := by
    apply (LinearMap.ker_eq_bot).mp
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  let R : M → FBL L ⧸ J.toSubmodule := fun y => Q (delta (hT y).choose)
  have hR (y : M) : S (R y) = delta y := by
    change induced T (delta (hT y).choose) = delta y
    rw [induced_delta, (hT y).choose_spec]
  let Rl : LatticeHom M (FBL L ⧸ J.toSubmodule) := {
    toFun := R
    map_sup' := fun x y => hS (by simp only [hR, map_sup])
    map_inf' := fun x y => hS (by simp only [hR, map_inf]) }
  have hRl : IsBoundedMap Rl := by
    refine ⟨1, fun y => ?_⟩
    exact (Submodule.Quotient.norm_mk_le J.toSubmodule (delta (hT y).choose)).trans
      (norm_delta_le_one _)
  have hid : S.toContinuousLinearMap.comp (lift Rl hRl) =
      ContinuousLinearMap.id ℝ (FBL M) := by
    apply continuousLinearMap_ext_delta _ _
      (continuousLinearMap_comp_isVecLatHom _ _ S.isVecLatHom (lift_isVecLatHom Rl hRl))
      VecLatHom.id.isVecLatHom
    intro y
    change S (lift Rl hRl (delta y)) = delta y
    rw [lift_delta]
    exact hR y
  intro f
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective J.toSubmodule (lift Rl hRl f)
  refine ⟨x, ?_⟩
  calc
    induced T x = S (Q x) := rfl
    _ = S (lift Rl hRl f) := congrArg S hx
    _ = f := congrArg (fun A : FBL M →L[ℝ] FBL M => A f) hid

end Induced

/-- If the induced map by a lattice homomorphism is injective between free Banach lattices,
then the lattice homomorphism is injective. -/
theorem injective_of_induced_injective {L : Type u} {M : Type v}
    [DistribLattice L] [DistribLattice M] [Nonempty L] [Nonempty M]
    (T : LatticeHom L M) (h : Function.Injective (induced T)) :
    Function.Injective T := by
  intro x y hxy
  apply delta_injective
  apply h
  rw [induced_delta, induced_delta, hxy]

/-- The lattice interval of all elements of `L` between `a` and `b` as a sublattice of `L`. -/
def intervalSublattice {L : Type u} [Lattice L] (a b : L) : Sublattice L where
  carrier := Set.Icc a b
  supClosed' := fun _ hx _ hy => ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩
  infClosed' := fun _ hx _ hy => ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩

/-- If `a ≤ b`, then the lattice interval `[a, b]` in `L` is nonempty. -/
theorem intervalNonempty {L : Type u} [Lattice L] (a b : L) (h : a ≤ b) :
    Nonempty (intervalSublattice a b) := ⟨⟨a, le_rfl, h⟩⟩

/-- The inclusion of a lattice interval `[a, b]` in `L` as a lattice homomorphism. -/
def intervalInclusion {L : Type u} [Lattice L] (a b : L) :
    LatticeHom (intervalSublattice a b) L where
  toFun := Subtype.val
  map_sup' := by intros; rfl
  map_inf' := by intros; rfl

/-- The explicit map from `L` onto the lattice interval `[a, b]` mapping `x` to `a ⊔ (x ⊓ b)`. -/
def intervalRetraction {L : Type u} [DistribLattice L] (a b : L) (h : a ≤ b) :
    LatticeHom L (intervalSublattice a b) where
  toFun x := ⟨a ⊔ (x ⊓ b), le_sup_left, sup_le h inf_le_right⟩
  map_sup' x y := by
    apply Subtype.ext
    change a ⊔ ((x ⊔ y) ⊓ b) = (a ⊔ (x ⊓ b)) ⊔ (a ⊔ (y ⊓ b))
    simp only [inf_sup_right, sup_sup_sup_comm, sup_idem]
  map_inf' x y := by
    apply Subtype.ext
    change a ⊔ ((x ⊓ y) ⊓ b) = (a ⊔ (x ⊓ b)) ⊓ (a ⊔ (y ⊓ b))
    simp only [← sup_inf_left, inf_assoc, inf_left_comm, inf_idem]

/-- The lattice interval `[a, b]` is a lattice retract of `L`. -/
theorem interval_retract {L : Type u} [DistribLattice L] (a b : L) (h : a ≤ b) :
    (intervalRetraction a b h).comp (intervalInclusion a b) =
      LatticeHom.id (intervalSublattice a b) := by
  apply DFunLike.ext
  intro x
  apply Subtype.ext
  exact (congrArg (fun z => a ⊔ z) (inf_eq_left.mpr x.property.2)).trans
    (sup_eq_right.mpr x.property.1)

/-- The vector lattice homomorphism between the free Banach lattices induced by the interval inclusion is an
isometry. -/
theorem interval_induced_isometry {L : Type u} [DistribLattice L] [Nonempty L]
    (a b : L) (h : a ≤ b) :
    let : Nonempty (intervalSublattice a b) := intervalNonempty a b h
    Isometry (induced (intervalInclusion a b)) := by
  let : Nonempty (intervalSublattice a b) := intervalNonempty a b h
  have hinv : (induced (intervalRetraction a b h)).comp (induced (intervalInclusion a b)) =
      ContinuousLinearMap.id ℝ (FBL (intervalSublattice a b)) := by
    rw [← induced_comp, interval_retract, induced_id]
  apply AddMonoidHomClass.isometry_of_norm (induced (intervalInclusion a b))
  intro f
  apply le_antisymm
  · simpa only [one_mul] using (induced (intervalInclusion a b)).le_of_opNorm_le
      (norm_induced_le_one _) f
  · have hf := congrArg (fun S : FBL (intervalSublattice a b) →L[ℝ]
        FBL (intervalSublattice a b) => S f) hinv
    calc
      ‖f‖ = ‖induced (intervalRetraction a b h) (induced (intervalInclusion a b) f)‖ :=
        congrArg norm hf.symm
      _ ≤ ‖induced (intervalInclusion a b) f‖ := by
        simpa only [one_mul] using (induced (intervalRetraction a b h)).le_of_opNorm_le
          (norm_induced_le_one _) _

/-- The image sublattice of a lattice homomorphism. -/
def imageSublattice {L : Type u} {M : Type v} [Lattice L] [Lattice M]
    (T : LatticeHom L M) : Sublattice M := Sublattice.LatticeHom.range T

/-- The image sublattice of a map from a nonempty lattice is nonempty. -/
instance imageNonempty {L : Type u} {M : Type v} [Lattice L] [Lattice M]
    [Nonempty L] (T : LatticeHom L M) : Nonempty (imageSublattice T) := by
  obtain ⟨x⟩ := ‹Nonempty L›
  exact ⟨⟨T x, x, rfl⟩⟩

/-- The inclusion of the image sublattice is a lattice homomorphism. -/
def imageInclusion {L : Type u} {M : Type v} [Lattice L] [Lattice M]
    (T : LatticeHom L M) : LatticeHom (imageSublattice T) M where
  toFun := Subtype.val
  map_sup' := by intros; rfl
  map_inf' := by intros; rfl

/-- Surjectivity of the induced vector lattice homomorphism depends only on the
image sublattice. -/
theorem induced_surjective_iff_image {L : Type u} {M : Type v}
    [DistribLattice L] [DistribLattice M] [Nonempty L] [Nonempty M]
    (T : LatticeHom L M) : Function.Surjective (induced T) ↔
      Function.Surjective (induced (imageInclusion T)) := by
  let Q : LatticeHom L (imageSublattice T) := {
    toFun := fun x => ⟨T x, x, rfl⟩
    map_sup' := fun x y => Subtype.ext (map_sup T x y)
    map_inf' := fun x y => Subtype.ext (map_inf T x y) }
  have hQ : Function.Surjective Q := by
    rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  have hT : T = (imageInclusion T).comp Q := by
    apply DFunLike.ext
    intro x
    rfl
  have hcomp : induced T = (induced (imageInclusion T)).comp (induced Q) := by
    exact (congrArg induced hT).trans (induced_comp Q (imageInclusion T))
  rw [hcomp]
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h y
    exact ⟨induced Q x, hx⟩
  · intro h y
    obtain ⟨z, hz⟩ := h y
    obtain ⟨x, hx⟩ := induced_surjective Q hQ z
    exact ⟨x, by change induced (imageInclusion T) (induced Q x) = y; rw [hx, hz]⟩

/-- Given a lattice homomorphism `T` from `L` to `M`, the map restricting an element of `Dual M` to
the image of `T` by precomposing it with `imageInclusion T`. -/
def imageBoundaryMap {L : Type u} {M : Type v} [Lattice L] [Lattice M]
    [Nonempty L] [Nonempty M] (T : LatticeHom L M)
    (a b : imageSublattice T) : Boundary a.val b.val → Boundary a b :=
  fun φ => ⟨dualMap (imageInclusion T) φ.val, φ.property⟩

set_option maxHeartbeats 800000 in
/-- When the image of a lattice homomorphism `T : L → M` contains both endpoints
of the target lattice, the induced vector lattice homomorphism is onto exactly when restriction
of elements of `Dual M` to the image is injective on the normalized boundary. -/
theorem induced_surjective_iff_boundary_injective {L : Type u} {M : Type v}
    [DistribLattice L] [DistribLattice M] [Nonempty L] [Nonempty M]
    (T : LatticeHom L M) (a b : imageSublattice T)
    (ha : ∀ y : M, a.val ≤ y) (hb : ∀ y : M, y ≤ b.val) :
    Function.Surjective (induced T) ↔ Function.Injective (imageBoundaryMap T a b) := by
  rw [induced_surjective_iff_image]
  constructor
  · intro h φ ψ hφψ
    have hdual : dualMap (imageInclusion T) φ.val = dualMap (imageInclusion T) ψ.val :=
      congrArg Subtype.val hφψ
    apply Subtype.ext
    apply Subtype.ext
    funext x
    obtain ⟨f, hf⟩ := h (delta x)
    have hval : repr (induced (imageInclusion T) f) φ.val =
        repr (induced (imageInclusion T) f) ψ.val := by
      rw [induced_repr, induced_repr, hdual]
    simpa only [hf, repr_delta] using hval
  · intro hinj
    have hc : Continuous (imageBoundaryMap T a b) := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact continuous_pi fun x => (continuous_apply x.val).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    obtain ⟨eM, _, heM⟩ := boundary_representation a.val b.val ha hb
    obtain ⟨eI, _, heI⟩ := boundary_representation a b
      (fun x => ha x.val) (fun x => hb x.val)
    intro f
    obtain ⟨g, hg⟩ := exists_extension_of_compact_injection hc hinj (eM f)
    refine ⟨eI.symm g, ?_⟩
    have hrepr (ζ : Boundary a b) : repr (eI.symm g) ζ.val = g ζ := by
      have he := congrArg (fun k : C(Boundary a b, ℝ) => k ζ) (heI (eI.symm g))
      change eI (eI.symm g) ζ = repr (eI.symm g) ζ.val at he
      rw [eI.apply_symm_apply] at he
      exact he.symm
    apply eM.injective
    rw [heM, heM]
    apply ContinuousMap.ext
    intro φ
    change repr (induced (imageInclusion T) (eI.symm g)) φ.val = repr f φ.val
    rw [induced_repr]
    calc
      repr (eI.symm g) (dualMap (imageInclusion T) φ.val) =
          g (imageBoundaryMap T a b φ) := hrepr (imageBoundaryMap T a b φ)
      _ = eM f φ := hg φ
      _ = repr f φ.val := congrArg (fun k : C(Boundary a.val b.val, ℝ) => k φ) (heM f)

section General
variable {L : Type u} {M : Type v}
  [Lattice L] [Lattice M] [Nonempty M]

/-- Given a lattice homomorphism `T` from `L` to `M`, the map `Phi_T` on scalar lattice homomorphisms
`Dual M` given by `Phi_T(φ)(x) = T(delta x)(φ)`. -/
def phi (T : VecLatHom (FBL L) (FBL M)) (φ : Dual M) (x : L) : ℝ :=
  repr (T (delta x)) φ

/-- `Phi_T(φ)` defines a lattice homomorphism from `L` to `ℝ` for every `φ : Dual M`. -/
theorem phi_lattice (T : VecLatHom (FBL L) (FBL M)) (φ : Dual M) :
    (∀ x y, phi T φ (x ⊔ y) = phi T φ x ⊔ phi T φ y) ∧
    (∀ x y, phi T φ (x ⊓ y) = phi T φ x ⊓ phi T φ y) := by
  constructor
  · intro x y
    simp only [phi, map_sup, (repr_isVecLatHom φ).map_sup']
  · intro x y
    simp only [phi, map_inf, (repr_isVecLatHom φ).map_inf']

/-- `|Phi_T(φ) (x)|` is bounded by the operator norm of `T`. -/
theorem abs_phi_le_norm (T : VecLatHom (FBL L) (FBL M)) (φ : Dual M) (x : L) :
    |phi T φ x| ≤ ‖T.toContinuousLinearMap‖ := by
  exact (abs_repr_le_norm _ _).trans <| by
    simpa only [mul_one, VecLatHom.toContinuousLinearMap_apply] using T.toContinuousLinearMap.le_of_opNorm_le_of_le
      le_rfl (norm_delta_le_one x)

/-- When `T` is a contraction, `Phi_T` defines a map from `Dual M` to `Dual L`. -/
def phiDual (T : VecLatHom (FBL L) (FBL M))
    (hT : ‖T.toContinuousLinearMap‖ ≤ 1) (φ : Dual M) : Dual L :=
  ⟨phi T φ, (phi_lattice T φ).1, (phi_lattice T φ).2,
    fun x => (abs_phi_le_norm T φ x).trans hT⟩

/--`Phi_T(φ)` is positively homogeneous on its partial scaling domain. -/
theorem phi_homogeneous (T : VecLatHom (FBL L) (FBL M))
    (r : ℝ) (hr : 0 ≤ r) (φ ψ : Dual M) (h : ∀ x, ψ.val x = r * φ.val x) :
    ∀ x, phi T ψ x = r * phi T φ x :=
  fun x => repr_homogeneous (T (delta x)) r hr φ ψ h

/-- A contractive vector lattice homomorphism `T`acts on
represented functions by composition with its induced map `Phi_T`. -/
theorem repr_eq_comp_phi [Nonempty L] (T : VecLatHom (FBL L) (FBL M))
    (hT : ‖T.toContinuousLinearMap‖ ≤ 1) (f : FBL L) (φ : Dual M) :
    repr (T f) φ = repr f (phiDual T hT φ) := by
  have h : (evalCLM φ).comp T.toContinuousLinearMap = evalCLM (phiDual T hT φ) := by
    apply continuousLinearMap_ext_delta _ _
      (continuousLinearMap_comp_isVecLatHom _ _ (repr_isVecLatHom φ) T.isVecLatHom)
      (repr_isVecLatHom _)
    intro x
    exact (repr_delta x (phiDual T hT φ)).symm
  exact congrArg (fun S : FBL L →L[ℝ] ℝ => S f) h

/-- The map `Phi_T` associated with a vector lattice homomorphism is continuous for the product
topology. -/
theorem continuous_phi (T : VecLatHom (FBL L) (FBL M)) :
    Continuous (phi T) := continuous_pi fun x => continuous_repr (T (delta x))

variable [Nonempty L]

/-- If a vector lattice homomorphism `T` has a dense range, then the map `Phi_T` is injective. -/
theorem phi_injective_of_denseRange (T : VecLatHom (FBL L) (FBL M))
    (hT : ‖T.toContinuousLinearMap‖ ≤ 1) (hd : DenseRange T) :
    Function.Injective (phi T) := by
  intro φ ψ h
  have hdual : phiDual T hT φ = phiDual T hT ψ := Subtype.ext h
  have heval : (fun f : FBL M => repr f φ) = (fun f => repr f ψ) :=
    hd.equalizer (evalCLM φ).continuous (evalCLM ψ).continuous (funext fun f => by
      change repr (T f) φ = repr (T f) ψ
      rw [repr_eq_comp_phi T hT, repr_eq_comp_phi T hT, hdual])
  apply Subtype.ext
  funext x
  simpa only [repr_delta] using congrFun heval (delta x)

omit [Nonempty L] [Nonempty M] in
/-- A vector lattice isometry between free Banach lattices defines a contractive linear map. -/
theorem equiv_operator_norm_le_one (e : BanachLatEquiv (FBL L) (FBL M)) :
    ‖e.toVecLatEquiv.toVecLatHom.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖e.toLinearIsometryEquiv f‖ ≤ 1 * ‖f‖
  rw [e.toLinearIsometryEquiv.norm_map, one_mul]

/-- A vector lattice isometry between `FBL L` and `FBL M` induces a map from `Dual M` to `Dual L`. -/
def phiOfEquiv (e : BanachLatEquiv (FBL L) (FBL M)) : Dual M → Dual L :=
  phiDual e.toVecLatEquiv.toVecLatHom (equiv_operator_norm_le_one e)

/-- A surjective Banach lattice isometry between `FBL L` and `FBL M` and its inverse induce maps between
`Dual M` and `Dual L` which one is the left inverse of the other. -/
theorem phiOfEquiv_symm_apply (e : BanachLatEquiv (FBL L) (FBL M)) (φ : Dual M) :
    phiOfEquiv e.symm (phiOfEquiv e φ) = φ := by
  apply Subtype.ext
  funext x
  change repr (e.symm (delta x)) (phiDual e.toVecLatEquiv.toVecLatHom
    (equiv_operator_norm_le_one e) φ) = φ.val x
  rw [← repr_eq_comp_phi]
  change repr (e.toLinearIsometryEquiv (e.toLinearIsometryEquiv.symm (delta x))) φ = φ.val x
  rw [e.toLinearIsometryEquiv.apply_symm_apply, repr_delta]

/-- A surjective Banach lattice isometry between `FBL L` and `FBL M` and induces a bijection between
`Dual M` and `Dual L`. -/
theorem phiOfEquiv_bijective (e : BanachLatEquiv (FBL L) (FBL M)) :
    Function.Bijective (phiOfEquiv e) := by
  exact ⟨Function.LeftInverse.injective (phiOfEquiv_symm_apply e),
    Function.RightInverse.surjective (phiOfEquiv_symm_apply e.symm)⟩

/-- A surjective Banach lattice isometry between `FBL L` and `FBL M` and its inverse induce maps between
`Dual M` and `Dual L` which are inverses of each other. -/
theorem phiOfEquiv_inverse (e : BanachLatEquiv (FBL L) (FBL M)) :
    Function.LeftInverse (phiOfEquiv e.symm) (phiOfEquiv e) ∧
    Function.RightInverse (phiOfEquiv e.symm) (phiOfEquiv e) :=
  ⟨phiOfEquiv_symm_apply e, phiOfEquiv_symm_apply e.symm⟩

/-- Every vector lattice homomorphism between `FBL L` and `FBL M` induces a map `phi_T` which
maps finite admissible families in `Dual M` to finite admissible families in `Dual L`. -/
theorem phi_finite_sum_bound (T : VecLatHom (FBL L) (FBL M))
    (n : ℕ) (φ : Fin n → Dual M) :
    (⨆ y : L, ∑ i, |phi T (φ i) y|) ≤
      ‖T.toContinuousLinearMap‖ * (⨆ x : M, ∑ i, |(φ i).val x|) := by
  have hb : BddAbove (Set.range (fun x : M => ∑ i, |(φ i).val x|)) := by
    refine ⟨n, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (φ i).property.2.2 x)
  have hC : 0 ≤ ⨆ x : M, ∑ i, |(φ i).val x| :=
    le_ciSup_of_le hb (Classical.choice ‹Nonempty M›) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  apply ciSup_le
  intro y
  calc
    (∑ i, |phi T (φ i) y|) ≤ (⨆ x : M, ∑ i, |(φ i).val x|) * ‖T (delta y)‖ :=
      sum_abs_repr_le_sup_mul_norm (T (delta y)) φ
    _ ≤ (⨆ x : M, ∑ i, |(φ i).val x|) * ‖T.toContinuousLinearMap‖ := by
      apply mul_le_mul_of_nonneg_left _ hC
      simpa only [mul_one, VecLatHom.toContinuousLinearMap_apply] using
        T.toContinuousLinearMap.le_of_opNorm_le_of_le le_rfl (norm_delta_le_one y)
    _ = ‖T.toContinuousLinearMap‖ * (⨆ x : M, ∑ i, |(φ i).val x|) := mul_comm _ _

end General

/-- If two lattices are order isomorphic, the corresponding free lattices are lattice isometric
via an isometry extending the order isomorphism. -/
theorem isometry_of_orderIso {L : Type u} {M : Type v} [Lattice L] [Lattice M]
    [Nonempty L] [Nonempty M] (e : L ≃o M) :
    ∃ E : BanachLatEquiv (FBL L) (FBL M), ∀ x, E (delta x) = delta (e x) := by
  let T : LatticeHom L M := { toFun := e, map_sup' := e.map_sup, map_inf' := e.map_inf }
  let S : LatticeHom M L := { toFun := e.symm, map_sup' := e.symm.map_sup, map_inf' := e.symm.map_inf }
  have hST : S.comp T = LatticeHom.id L := by
    apply DFunLike.ext
    exact e.symm_apply_apply
  have hTS : T.comp S = LatticeHom.id M := by
    apply DFunLike.ext
    exact e.apply_symm_apply
  have hinv (f : FBL L) : induced S (induced T f) = f := by
    have h : (induced S).comp (induced T) = ContinuousLinearMap.id ℝ (FBL L) := by
      rw [← induced_comp, hST, induced_id]
    exact congrArg (fun Q : FBL L →L[ℝ] FBL L => Q f) h
  have hright (f : FBL M) : induced T (induced S f) = f := by
    have h : (induced T).comp (induced S) = ContinuousLinearMap.id ℝ (FBL M) := by
      rw [← induced_comp, hTS, induced_id]
    exact congrArg (fun Q : FBL M →L[ℝ] FBL M => Q f) h
  have hnorm (f : FBL L) : ‖induced T f‖ = ‖f‖ := by
    apply le_antisymm
    · simpa only [one_mul] using (induced T).le_of_opNorm_le (norm_induced_le_one T) f
    · calc
        ‖f‖ = ‖induced S (induced T f)‖ := congrArg norm (hinv f).symm
        _ ≤ ‖induced T f‖ := by
          simpa only [one_mul] using (induced S).le_of_opNorm_le (norm_induced_le_one S) _
  exact ⟨{
    toLinearEquiv := {
      toLinearMap := (induced T).toLinearMap
      invFun := induced S
      left_inv := hinv
      right_inv := hright }
    norm_map' := hnorm
    map_sup' := (induced_isVecLatHom T).map_sup'
    map_inf' := (induced_isVecLatHom T).map_inf' }, induced_delta T⟩

end FBLOverLattice
