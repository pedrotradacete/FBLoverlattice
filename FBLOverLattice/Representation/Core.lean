import FBLOverLattice.Construction.Basic
import FBLOverLattice.Lattice.Separation
import FBLOverLattice.Density.StoneWeierstrass
import FBLOverLattice.Construction.Expressions
import BanLat.Examples.CofK.Basic
import BanLat.Pi
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Connected.PathConnected

/-! # The pointwise dual and functional representation from Section 2 -/

noncomputable section
open scoped BigOperators ENNReal

universe u
namespace FBLOverLattice

/-- The lattice homomorphisms from the lattice `L` to `[-1,1]`. -/
def Dual (L : Type u) [Lattice L] :=
  {φ : L → ℝ // (∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) ∧
    (∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) ∧ ∀ x, |φ x| ≤ 1}

/-- The lattice homomorphisms from the lattice `L` to `[-1,1]` equipped with the product topology from
`[-1,1]^L`. -/
instance {L : Type u} [Lattice L] : TopologicalSpace (Dual L) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- `Dual L` with the product topology is Hausdorff. -/
instance dualT2Space {L : Type u} [Lattice L] : T2Space (Dual L) :=
  inferInstanceAs (T2Space (Subtype _))

/-- `Dual L` with the product topology is compact. -/
instance dualCompactSpace {L : Type u} [Lattice L] : CompactSpace (Dual L) := by
  apply isCompact_iff_compactSpace.mp
  have hclosed : IsClosed {φ : L → ℝ | (∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) ∧
      (∀ x y, φ (x ⊓ y) = φ x ⊓ φ y) ∧ ∀ x, |φ x| ≤ 1} := by
    have heval (x : L) : Continuous (fun φ : L → ℝ => φ x) := continuous_apply x
    simpa only [Set.ofPred_forall, Set.ofPred_and] using
      (isClosed_iInter fun x : L => isClosed_iInter fun y : L =>
      isClosed_eq (heval (x ⊔ y)) ((heval x).sup (heval y))).inter
      ((isClosed_iInter fun x : L => isClosed_iInter fun y : L =>
        isClosed_eq (heval (x ⊓ y)) ((heval x).inf (heval y))).inter
        (isClosed_iInter fun x : L => isClosed_le (heval x).abs
          (continuous_const : Continuous (fun _ : L → ℝ => (1 : ℝ)))))
  exact (isCompact_pi_infinite fun _ : L => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
    hclosed (fun φ hφ x => abs_le.mp (hφ.2.2 x))

/-- `φ : Dual L` as a lattice homomorphism from `L` to `ℝ`. -/
def dualHom {L : Type u} [Lattice L] (φ : Dual L) : LatticeHom L ℝ where
  toFun := φ.val
  map_sup' := φ.property.1
  map_inf' := φ.property.2.1

/-- The constant zero function on `L`as the zero element of `Dual L`. -/
def zeroDual (L : Type u) [Lattice L] : Dual L :=
  ⟨fun _ => 0, by simp⟩

/-- The function mapping each element of `L` to a constant value `c` as an element of `Dual L`. -/
def constantDual (L : Type u) [Lattice L] (c : ℝ) (hc : |c| ≤ 1) : Dual L :=
  ⟨fun _ => c, by simp [hc]⟩

/-- A function from `Dual L` to `ℝ` is positively homogeneous if `f (r * φ) = r * f (φ)` for all `r ≥ 0` and `φ, ψ : Dual L`. -/
def PositivelyHomogeneous {L : Type u} [Lattice L] (f : Dual L → ℝ) : Prop :=
  ∀ (r : ℝ), 0 ≤ r → ∀ φ ψ : Dual L,
    (∀ x, ψ.val x = r * φ.val x) → f ψ = r * f φ

/-- The constraint `sup_{x : L} ∑ i, |φ_i x| ≤ 1` on a finite family `φ : Fin n → Dual L`. -/
def Admissible {L : Type u} [Lattice L] {n : ℕ} (φ : Fin n → Dual L) : Prop :=
  ∀ x : L, ∑ i, |(φ i).val x| ≤ 1

/-- Equation (1) (`eq:FBL-L-norm`), for the free norm of `f : Dual L → ℝ` as the (possibly infinite) supremum of `\sum |f(φ i)|` when `φ : Fin n → Dual L` is admissible. -/
def freeENorm {L : Type u} [Lattice L] (f : Dual L → ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (φ : Fin n → Dual L) (_ : Admissible φ),
    ∑ i, ENNReal.ofReal |f (φ i)|

/-- Equation (1) (`eq:FBL-L-norm`) as the real-valued supremum supremum of `\sum |f(φ i)|` when `φ : Fin n → Dual L` is admissible. -/
def freeNorm {L : Type u} [Lattice L] (f : Dual L → ℝ) : ℝ :=
  (freeENorm f).toReal

/-- The zero function is positively homogeneous on `Dual L`. -/
theorem PositivelyHomogeneous.zero {L : Type u} [Lattice L] :
    PositivelyHomogeneous (0 : Dual L → ℝ) := by
  intro r _ φ ψ _
  simp

/-- Pointwise addition preserves positive homogeneity on `Dual L`. -/
theorem PositivelyHomogeneous.add {L : Type u} [Lattice L]
    {f g : Dual L → ℝ} (hf : PositivelyHomogeneous f) (hg : PositivelyHomogeneous g) :
    PositivelyHomogeneous (f + g) := by
  intro r hr φ ψ h
  change f ψ + g ψ = r * (f φ + g φ)
  rw [hf r hr φ ψ h, hg r hr φ ψ h, mul_add]

/-- Multiplying a positively homogeneous function on `Dual L` by any real scalar preserves positive homogeneity. -/
theorem PositivelyHomogeneous.smul {L : Type u} [Lattice L]
    {f : Dual L → ℝ} (hf : PositivelyHomogeneous f) (c : ℝ) :
    PositivelyHomogeneous (c • f) := by
  intro r hr φ ψ h
  change c * f ψ = r * (c * f φ)
  rw [hf r hr φ ψ h]
  ring

/-- The pointwise maximum of two positively homogeneous functions on `Dual L` is positively homogeneous. -/
theorem PositivelyHomogeneous.sup {L : Type u} [Lattice L]
    {f g : Dual L → ℝ} (hf : PositivelyHomogeneous f) (hg : PositivelyHomogeneous g) :
    PositivelyHomogeneous (f ⊔ g) := by
  intro r hr φ ψ h
  change f ψ ⊔ g ψ = r * (f φ ⊔ g φ)
  rw [hf r hr φ ψ h, hg r hr φ ψ h, mul_max_of_nonneg _ _ hr]

/-- The zero function  on `Dual L` has free norm equal to zero. -/
@[simp] theorem freeENorm_zero {L : Type u} [Lattice L] :
    freeENorm (0 : Dual L → ℝ) = 0 := by
  simp [freeENorm]

/-- The free norm on functions from `Dual L` to `ℝ` is monotone with respect to domination by pointwise absolute value. -/
theorem freeENorm_mono_abs {L : Type u} [Lattice L] {f g : Dual L → ℝ}
    (h : ∀ φ, |f φ| ≤ |g φ|) : freeENorm f ≤ freeENorm g := by
  exact iSup_mono fun _ => iSup_mono fun φ => iSup_mono fun _ =>
    Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal (h (φ i))

/-- The free norm on functions from `Dual L` to `ℝ` satisfies the triangle inequality. -/
theorem freeENorm_add_le {L : Type u} [Lattice L] (f g : Dual L → ℝ) :
    freeENorm (f + g) ≤ freeENorm f + freeENorm g := by
  refine iSup_le fun n => iSup_le fun φ => iSup_le fun hφ => ?_
  calc
    ∑ i, ENNReal.ofReal |(f + g) (φ i)| ≤
        ∑ i, (ENNReal.ofReal |f (φ i)| + ENNReal.ofReal |g (φ i)|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans_eq
        (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))
    _ = (∑ i, ENNReal.ofReal |f (φ i)|) + ∑ i, ENNReal.ofReal |g (φ i)| :=
      Finset.sum_add_distrib
    _ ≤ freeENorm f + freeENorm g := add_le_add
      (le_iSup_of_le n (le_iSup_of_le φ (le_iSup_of_le hφ le_rfl)))
      (le_iSup_of_le n (le_iSup_of_le φ (le_iSup_of_le hφ le_rfl)))

/-- The free norm on functions from `Dual L` to `ℝ` scales by the absolute value of a real scalar. -/
theorem freeENorm_smul {L : Type u} [Lattice L] (c : ℝ) (f : Dual L → ℝ) :
    freeENorm (c • f) = ENNReal.ofReal |c| * freeENorm f := by
  simp only [freeENorm, Pi.smul_apply, smul_eq_mul, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg c), ENNReal.mul_iSup, Finset.mul_sum]

/-- The free norm on functions from `Dual L` to `ℝ` of a pointwise supremum is bounded by the sum of
the two free norms. -/
theorem freeENorm_sup_le {L : Type u} [Lattice L] (f g : Dual L → ℝ) :
    freeENorm (f ⊔ g) ≤ freeENorm f + freeENorm g := by
  calc
    freeENorm (f ⊔ g) ≤ freeENorm (fun φ => |f φ| + |g φ|) := by
      apply freeENorm_mono_abs
      intro φ
      calc
        |(f ⊔ g) φ| ≤ |f φ| + |g φ| :=
          abs_max_le_max_abs_abs.trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |(|f φ| + |g φ|)| :=
          (abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).symm
    _ ≤ freeENorm (fun φ => |f φ|) + freeENorm (fun φ => |g φ|) := freeENorm_add_le _ _
    _ = freeENorm f + freeENorm g := by simp only [freeENorm, abs_abs]

/-- The free norm on functions from `Dual L` to `ℝ` is larger or equal to `|f φ|` for any `φ : Dual L`. -/
theorem ofReal_abs_le_freeENorm {L : Type u} [Lattice L]
    (f : Dual L → ℝ) (φ : Dual L) : ENNReal.ofReal |f φ| ≤ freeENorm f := by
  have hφ : Admissible (fun _ : Fin 1 => φ) := by
    intro x
    simpa using φ.property.2.2 x
  have h : (∑ i : Fin 1, ENNReal.ofReal |f φ|) ≤ freeENorm f :=
    le_iSup_of_le 1 (le_iSup_of_le (fun _ : Fin 1 => φ) (le_iSup_of_le hφ le_rfl))
  simpa using h

/-- For any element `x` in the lattice `L`, the coordinate function `coordinate x` is a function mapping `φ : Dual L` to `φ (x)` in `ℝ`. -/
def coordinate {L : Type u} [Lattice L] (x : L) (φ : Dual L) : ℝ := φ.val x

/-- The coordinate function `coordinate x` is positively homogeneous. -/
theorem coordinate_homogeneous {L : Type u} [Lattice L] (x : L) :
    PositivelyHomogeneous (coordinate x) := by
  exact fun _ _ _ _ h => h x

/-- The free norm of the coordinate function `coordinate x` is at most one. -/
theorem coordinate_freeENorm_le_one {L : Type u} [Lattice L] (x : L) :
    freeENorm (coordinate x) ≤ 1 := by
  refine iSup_le fun n => iSup_le fun φ => iSup_le fun hφ => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (coordinate x (φ i)))]
  exact (ENNReal.ofReal_le_ofReal (hφ x)).trans_eq (by simp)

/-- The supremum of the absolute coordinate values of `φ : Dual L`. -/
private def dualMagnitude {L : Type u} [Lattice L] (φ : Dual L) : ℝ :=
  ⨆ x, |φ.val x|

/-- Every coordinate modulus is bounded by the supremum defining `dualMagnitude φ`. -/
private theorem abs_le_dualMagnitude {L : Type u} [Lattice L]
    (φ : Dual L) (x : L) : |φ.val x| ≤ dualMagnitude φ :=
  le_ciSup (show BddAbove (Set.range fun y => |φ.val y|) from
    ⟨1, fun _ ⟨y, hy⟩ => hy ▸ φ.property.2.2 y⟩) x

/-- The sum of `dualMagnitude φ_i` over an admissible family `φ : Fin n → Dual L` is at
most two. -/
private theorem sum_dualMagnitude_le_two {L : Type u} [Lattice L] [Nonempty L]
    {n : ℕ} (φ : Fin n → Dual L) (hφ : Admissible φ) :
    ∑ i, dualMagnitude (φ i) ≤ 2 := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    have hpoints (x : Fin (n + 1) → L) : ∑ i, |(φ i).val (x i)| ≤ 2 := by
      let a := Finset.univ.inf' Finset.univ_nonempty x
      let b := Finset.univ.sup' Finset.univ_nonempty x
      have hbound (i : Fin (n + 1)) : |(φ i).val (x i)| ≤ |(φ i).val a| + |(φ i).val b| := by
        have hlow := OrderHomClass.monotone (dualHom (φ i)) (Finset.inf'_le x (Finset.mem_univ i))
        have hupp := OrderHomClass.monotone (dualHom (φ i)) (Finset.le_sup' x (Finset.mem_univ i))
        change (φ i).val a ≤ (φ i).val (x i) at hlow
        change (φ i).val (x i) ≤ (φ i).val b at hupp
        apply abs_le.mpr
        constructor
        · have := neg_abs_le ((φ i).val a)
          have := abs_nonneg ((φ i).val b)
          linarith
        · have := le_abs_self ((φ i).val b)
          have := abs_nonneg ((φ i).val a)
          linarith
      calc
        ∑ i, |(φ i).val (x i)| ≤ ∑ i, (|(φ i).val a| + |(φ i).val b|) :=
          Finset.sum_le_sum fun i _ => hbound i
        _ = (∑ i, |(φ i).val a|) + ∑ i, |(φ i).val b| := Finset.sum_add_distrib
        _ ≤ 2 := by linarith [hφ a, hφ b]
    apply le_of_forall_pos_lt_add
    intro ε hε
    have hn : 0 < (n + 1 : ℝ) := by positivity
    choose x hx using fun i : Fin (n + 1) =>
      exists_lt_of_lt_ciSup (show dualMagnitude (φ i) - ε / (n + 1) <
        ⨆ y, |(φ i).val y| from sub_lt_self _ (div_pos hε hn))
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i (_ : i ∈ Finset.univ) => (sub_lt_iff_lt_add.mp (hx i)))
    have hs : (∑ i, dualMagnitude (φ i)) < (∑ i, |(φ i).val (x i)|) + ε := by
      simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        mul_div_cancel₀ _ (ne_of_gt hn)] using hsum
    linarith [hpoints x]

/-- A continuous homogeneous function `f` at `φ : Dual L` is bounded by `dualMagnitude φ` times the uniform norm of `f`. -/
private theorem homogeneous_abs_le_dualMagnitude {L : Type u} [Lattice L] [Nonempty L]
    (f : C(Dual L, ℝ)) (hh : PositivelyHomogeneous f) (φ : Dual L) :
    |f φ| ≤ dualMagnitude φ * ‖f‖ := by
  have ht : 0 ≤ dualMagnitude φ := (abs_nonneg (φ.val (Classical.choice ‹Nonempty L›))).trans
    (abs_le_dualMagnitude φ _)
  by_cases hz : dualMagnitude φ = 0
  · have hφ (x : L) : φ.val x = 0 := by
      apply abs_eq_zero.mp
      exact le_antisymm (by simpa only [hz] using abs_le_dualMagnitude φ x) (abs_nonneg _)
    have hf := hh 0 (le_refl 0) φ φ (fun x => by simp [hφ x])
    simpa only [hz, zero_mul, abs_zero] using le_of_eq (congrArg abs hf)
  · let ψ : Dual L := ⟨fun x => (dualMagnitude φ)⁻¹ * φ.val x, by
      refine ⟨fun x y => ?_, fun x y => ?_, fun x => ?_⟩
      · exact (congrArg (fun t : ℝ => (dualMagnitude φ)⁻¹ * t) (φ.property.1 x y)).trans
          (mul_max_of_nonneg _ _ (inv_nonneg.mpr ht))
      · exact (congrArg (fun t : ℝ => (dualMagnitude φ)⁻¹ * t) (φ.property.2.1 x y)).trans
          (mul_min_of_nonneg _ _ (inv_nonneg.mpr ht))
      · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr ht)]
        exact (mul_le_mul_of_nonneg_left (abs_le_dualMagnitude φ x) (inv_nonneg.mpr ht)).trans_eq
          (inv_mul_cancel₀ hz)⟩
    have hf : f φ = dualMagnitude φ * f ψ := hh _ ht ψ φ (fun x => by
      change φ.val x = dualMagnitude φ * ((dualMagnitude φ)⁻¹ * φ.val x)
      rw [mul_inv_cancel_left₀ hz])
    rw [hf, abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ψ) ht

/-- Every continuous positively homogeneous function on `Dual L` has free norm
bounded by twice its uniform norm. -/
theorem freeENorm_continuous_homogeneous_le {L : Type u} [Lattice L] [Nonempty L]
    (f : C(Dual L, ℝ)) (hh : PositivelyHomogeneous f) :
    freeENorm f ≤ ENNReal.ofReal (2 * ‖f‖) := by
  refine iSup_le fun n => iSup_le fun φ => iSup_le fun hφ => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (f (φ i)))]
  apply ENNReal.ofReal_le_ofReal
  calc
    ∑ i, |f (φ i)| ≤ ∑ i, dualMagnitude (φ i) * ‖f‖ :=
      Finset.sum_le_sum fun i _ => homogeneous_abs_le_dualMagnitude f hh (φ i)
    _ = (∑ i, dualMagnitude (φ i)) * ‖f‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * ‖f‖ := mul_le_mul_of_nonneg_right (sum_dualMagnitude_le_two φ hφ) (norm_nonneg f)

/-- The Banach lattice homomorphism from `FBL L` to `ℝ` defined by the unique extension of `φ : L → ℝ`. -/
def evalCLM {L : Type u} [Lattice L] [Nonempty L] (φ : Dual L) : FBL L →L[ℝ] ℝ :=
  lift (dualHom φ) ⟨1, fun x => by
    change ‖φ.val x‖ ≤ 1
    simpa only [Real.norm_eq_abs] using φ.property.2.2 x⟩

/-- Functional representation of `f : FBL L` with value at `φ : Dual L` given by `evalCLM φ f`. -/
def repr {L : Type u} [Lattice L] [Nonempty L] (f : FBL L) (φ : Dual L) : ℝ :=
  evalCLM φ f

/-- The functional representation of the generators of the free Banach lattice correspond to the coordinate functions. -/
theorem repr_delta {L : Type u} [Lattice L] [Nonempty L] (x : L) (φ : Dual L) :
    repr (delta x) φ = φ.val x := by
  exact lift_delta _ _ x

/-- The functional representation is a vector lattice homomorphism. -/
theorem repr_isVecLatHom {L : Type u} [Lattice L] [Nonempty L] (φ : Dual L) :
    IsVecLatHom (fun f : FBL L => repr f φ) := by
  exact lift_isVecLatHom _ _

/-- The functional representation of the zero element in the free Banach lattice is identically zero. -/
@[simp] theorem repr_zero {L : Type u} [Lattice L] [Nonempty L] (φ : Dual L) :
    repr (0 : FBL L) φ = 0 := (evalCLM φ).map_zero

/-- Functional representation sends addition to pointwise addition. -/
@[simp] theorem repr_add {L : Type u} [Lattice L] [Nonempty L]
    (f g : FBL L) (φ : Dual L) : repr (f + g) φ = repr f φ + repr g φ :=
  (evalCLM φ).map_add f g

/-- Functional representation commutes with real scalar multiplication. -/
@[simp] theorem repr_smul {L : Type u} [Lattice L] [Nonempty L]
    (r : ℝ) (f : FBL L) (φ : Dual L) : repr (r • f) φ = r * repr f φ :=
  (evalCLM φ).map_smul r f

/-- Functional representation commutes with negation. -/
@[simp] theorem repr_neg {L : Type u} [Lattice L] [Nonempty L]
    (f : FBL L) (φ : Dual L) : repr (-f) φ = -repr f φ :=
  (evalCLM φ).map_neg f

/-- Functional representation sends subtraction to pointwise subtraction. -/
@[simp] theorem repr_sub {L : Type u} [Lattice L] [Nonempty L]
    (f g : FBL L) (φ : Dual L) : repr (f - g) φ = repr f φ - repr g φ :=
  (evalCLM φ).map_sub f g

/-- Functional representation sends the lattice supremum to the pointwise maximum. -/
@[simp] theorem repr_sup {L : Type u} [Lattice L] [Nonempty L]
    (f g : FBL L) (φ : Dual L) : repr (f ⊔ g) φ = repr f φ ⊔ repr g φ :=
  (repr_isVecLatHom φ).map_sup' f g

/-- Functional representation sends the lattice infimum to the pointwise minimum. -/
@[simp] theorem repr_inf {L : Type u} [Lattice L] [Nonempty L]
    (f g : FBL L) (φ : Dual L) : repr (f ⊓ g) φ = repr f φ ⊓ repr g φ :=
  (repr_isVecLatHom φ).map_inf' f g

/-- Functional representation of `f : FBL L` is continuous in the pointwise dual topology. -/
theorem continuous_repr {L : Type u} [Lattice L] [Nonempty L] (f : FBL L) :
    Continuous (repr f) := by
  let T : LatticeHom L C(Dual L, ℝ) := {
    toFun := fun x => ⟨coordinate x, (continuous_apply x).comp continuous_subtype_val⟩
    map_sup' := fun x y => ContinuousMap.ext fun φ => φ.property.1 x y
    map_inf' := fun x y => ContinuousMap.ext fun φ => φ.property.2.1 x y }
  have hT : IsBoundedMap T := ⟨1, fun x => (ContinuousMap.norm_le _ zero_le_one).mpr
    (fun φ => by
      change ‖φ.val x‖ ≤ 1
      simpa only [Real.norm_eq_abs] using φ.property.2.2 x)⟩
  let S := lift T hT
  have heval (φ : Dual L) : (ContinuousMap.evalCLM ℝ φ).comp S = evalCLM φ := by
    refine hom_ext _ _ ?_ (repr_isVecLatHom φ) ?_
    · exact {
        map_add := ((ContinuousMap.evalCLM ℝ φ).comp S).map_add
        map_smul := ((ContinuousMap.evalCLM ℝ φ).comp S).map_smul
        map_sup' := fun x y => congrArg (fun g : C(Dual L, ℝ) => g φ)
          ((lift_isVecLatHom T hT).map_sup' x y)
        map_inf' := fun x y => congrArg (fun g : C(Dual L, ℝ) => g φ)
          ((lift_isVecLatHom T hT).map_inf' x y) }
    · intro x
      change S (delta x) φ = repr (delta x) φ
      rw [repr_delta]
      change lift T hT (delta x) φ = φ.val x
      rw [lift_delta]
      rfl
  have hfun : repr f = (S f : Dual L → ℝ) := by
    funext φ
    exact (congrArg (fun R : FBL L →L[ℝ] ℝ => R f) (heval φ)).symm
  rw [hfun]
  exact (S f).continuous

/-- The functional representation of `f : FBL L` as a continuous function on `Dual L`. -/
def asContinuousFunction {L : Type u} [Lattice L] [Nonempty L] (f : FBL L) :
    C(Dual L, ℝ) := ⟨repr f, continuous_repr f⟩

/-- The functional representation of `f : FBL L` is positively homogeneous. -/
theorem repr_homogeneous {L : Type u} [Lattice L] [Nonempty L] (f : FBL L) :
    PositivelyHomogeneous (repr f) := by
  intro r hr φ ψ h
  have hscale : IsVecLatHom (r • evalCLM φ : FBL L →L[ℝ] ℝ) := {
    map_add := (r • evalCLM φ).map_add
    map_smul := (r • evalCLM φ).map_smul
    map_sup' := fun x y => by
      change r * repr (x ⊔ y) φ = (r * repr x φ) ⊔ (r * repr y φ)
      rw [(repr_isVecLatHom φ).map_sup', mul_max_of_nonneg _ _ hr]
    map_inf' := fun x y => by
      change r * repr (x ⊓ y) φ = (r * repr x φ) ⊓ (r * repr y φ)
      rw [(repr_isVecLatHom φ).map_inf', mul_min_of_nonneg _ _ hr] }
  have heq : evalCLM ψ = r • evalCLM φ := by
    apply hom_ext _ _ (repr_isVecLatHom ψ) hscale
    intro x
    change repr (delta x) ψ = r * repr (delta x) φ
    simpa only [repr_delta] using h x
  exact congrArg (fun R : FBL L →L[ℝ] ℝ => R f) heq

/-- For every `f : FBL L`, and `φ : Fin n → Dual L`, we have ` ∑ i, |f (φ i)|` is bounded
by `sup_{x : L} ∑ i, |φ_i x|` times the supremum norm of `f`. -/
theorem sum_abs_repr_le_sup_mul_norm {L : Type u} [Lattice L] [Nonempty L]
    (f : FBL L) {n : ℕ} (φ : Fin n → Dual L) :
    ∑ i, |repr f (φ i)| ≤ (⨆ x, ∑ i, |(φ i).val x|) * ‖f‖ := by
  let T : LatticeHom L (PiLp 1 (fun _ : Fin n => ℝ)) := {
    toFun := fun x => WithLp.toLp 1 (fun i => (φ i).val x)
    map_sup' := fun x y => by
      apply WithLp.ofLp_injective 1
      funext i
      exact (φ i).property.1 x y
    map_inf' := fun x y => by
      apply WithLp.ofLp_injective 1
      funext i
      exact (φ i).property.2.1 x y }
  have hTnorm (x : L) : ‖T x‖ ≤ (n : ℝ) := by
    rw [PiLp.norm_eq_of_L1]
    change (∑ i, ‖(φ i).val x‖) ≤ (n : ℝ)
    simpa only [Real.norm_eq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (φ i).property.2.2 x)
  have hT : IsBoundedMap T := ⟨n, hTnorm⟩
  let S := lift T hT
  have hSnorm : ‖S‖ = ⨆ x, ∑ i, |(φ i).val x| := by
    have hnorm : ‖S‖ = ⨆ x, ‖T x‖ := norm_lift T hT
    rw [hnorm]
    congr 1
    funext x
    rw [PiLp.norm_eq_of_L1]
    rfl
  have heval (i : Fin n) : (PiLp.proj 1 (fun _ : Fin n => ℝ) i).comp S = evalCLM (φ i) := by
    refine hom_ext _ _ ?_ (repr_isVecLatHom (φ i)) ?_
    · exact {
        map_add := ((PiLp.proj 1 (fun _ : Fin n => ℝ) i).comp S).map_add
        map_smul := ((PiLp.proj 1 (fun _ : Fin n => ℝ) i).comp S).map_smul
        map_sup' := fun x y => congrArg (fun g : PiLp 1 (fun _ : Fin n => ℝ) => g i)
          ((lift_isVecLatHom T hT).map_sup' x y)
        map_inf' := fun x y => congrArg (fun g : PiLp 1 (fun _ : Fin n => ℝ) => g i)
          ((lift_isVecLatHom T hT).map_inf' x y) }
    · intro x
      change S (delta x) i = repr (delta x) (φ i)
      rw [repr_delta]
      change lift T hT (delta x) i = (φ i).val x
      rw [lift_delta]
      rfl
  calc
    ∑ i, |repr f (φ i)| = ‖S f‖ := by
      rw [PiLp.norm_eq_of_L1]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.norm_eq_abs]
      exact congrArg abs (congrArg (fun R : FBL L →L[ℝ] ℝ => R f) (heval i)).symm
    _ ≤ ‖S‖ * ‖f‖ := S.le_opNorm f
    _ = (⨆ x, ∑ i, |(φ i).val x|) * ‖f‖ := by rw [hSnorm]

/-- For every `f : FBL L` and `φ : Fin n → Dual L` with `sup_{x : L} ∑ i, |φ_i x| ≤ 1`,
the sum `\sum i, |repr f (φ i)|` is bounded by the supremum norm of `f`. -/
theorem sum_abs_repr_le_norm {L : Type u} [Lattice L] [Nonempty L]
    (f : FBL L) {n : ℕ} (φ : Fin n → Dual L) (hφ : Admissible φ) :
    ∑ i, |repr f (φ i)| ≤ ‖f‖ := by
  exact (sum_abs_repr_le_sup_mul_norm f φ).trans
    ((mul_le_mul_of_nonneg_right (ciSup_le hφ) (norm_nonneg f)).trans_eq (one_mul _))

/-- The free norm of `repr f` is bounded by the supremum norm of `f`. -/
theorem repr_freeENorm_le {L : Type u} [Lattice L] [Nonempty L] (f : FBL L) :
    freeENorm (repr f) ≤ ENNReal.ofReal ‖f‖ := by
  refine iSup_le fun n => iSup_le fun φ => iSup_le fun hφ => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (repr f (φ i)))]
  exact ENNReal.ofReal_le_ofReal (sum_abs_repr_le_norm f φ hφ)

/-- For every `f : FBL L`, the functional representation `repr f` has finite free norm. -/
theorem repr_freeENorm_ne_top {L : Type u} [Lattice L] [Nonempty L] (f : FBL L) :
    freeENorm (repr f) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (repr_freeENorm_le f)

/-- For every `f : FBL L` and `φ : Dual L`, `|repr f φ|` is bounded by the quotient free norm of `f`. -/
theorem abs_repr_le_norm {L : Type u} [Lattice L] [Nonempty L]
    (f : FBL L) (φ : Dual L) : |repr f φ| ≤ ‖f‖ := by
  have hnorm : ‖evalCLM φ‖ ≤ 1 := by
    have hn : ‖evalCLM φ‖ = ⨆ x, ‖φ.val x‖ := norm_lift _ _
    rw [hn]
    exact ciSup_le fun x => by
      simpa only [dualHom, LatticeHom.coe_mk, Real.norm_eq_abs] using φ.property.2.2 x
  calc
    |repr f φ| = ‖evalCLM φ f‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖evalCLM φ‖ * ‖f‖ := (evalCLM φ).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- The uniform norm of the continuous representation is bounded by the quotient free norm. -/
theorem norm_asContinuousFunction_le {L : Type u} [Lattice L] [Nonempty L]
    (f : FBL L) : ‖asContinuousFunction f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun φ => by
    change ‖repr f φ‖ ≤ ‖f‖
    simpa only [Real.norm_eq_abs] using abs_repr_le_norm f φ

/-- The functional representation of the free Banach lattice `FBL L` bundled as a continuous linear map
into continuous functions on `Dual L` with their uniform norm. -/
private def reprContinuousLinearMap {L : Type u} [Lattice L] [Nonempty L] :
    FBL L →L[ℝ] C(Dual L, ℝ) :=
  ({ toFun := asContinuousFunction
     map_add' := fun f g => ContinuousMap.ext (repr_add f g)
     map_smul' := fun r f => ContinuousMap.ext (repr_smul r f) } :
     FBL L →ₗ[ℝ] C(Dual L, ℝ)).mkContinuous 1 (by
       intro f
       change ‖asContinuousFunction f‖ ≤ 1 * ‖f‖
       simpa only [one_mul] using norm_asContinuousFunction_le f)

/-- The quotient free norm is at most twice the uniform norm of the functional representation. -/
theorem norm_le_two_norm_asContinuousFunction {L : Type u} [Lattice L] [Nonempty L]
    (f : FBL L) : ‖f‖ ≤ 2 * ‖asContinuousFunction f‖ := by
  let R : FBL L →L[ℝ] C(Dual L, ℝ) := reprContinuousLinearMap
  have hclosed : IsClosed {g : FBL L | ‖g‖ ≤ 2 * ‖R g‖} :=
    isClosed_le continuous_norm (continuous_const.mul (continuous_norm.comp R.continuous))
  have hbound : (FVL L : Set (FBL L)) ⊆ {g : FBL L | ‖g‖ ≤ 2 * ‖R g‖} := by
    intro g hg
    apply FVL_norm_le_twice_scalar_bound g hg
    intro φ hφ
    let ψ : Dual L := ⟨φ, φ.map_sup', φ.map_inf', hφ⟩
    change |repr g ψ| ≤ ‖asContinuousFunction g‖
    change ‖(asContinuousFunction g) ψ‖ ≤ ‖asContinuousFunction g‖
    exact ContinuousMap.norm_coe_le_norm (asContinuousFunction g) ψ
  exact closure_minimal hbound hclosed ((dense_FVL L) f)

/-- The functional representation of `FBL L` as continuous functions on `Dual L` is injective. -/
theorem repr_injective {L : Type u} [Lattice L] [Nonempty L] :
    Function.Injective (repr (L := L)) := by
  intro f g h
  have hzero : repr (f - g) = 0 := by
    funext φ
    change evalCLM φ (f - g) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun h φ)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have hc : asContinuousFunction (f - g) = 0 := ContinuousMap.ext (congrFun hzero)
  have hn := norm_le_two_norm_asContinuousFunction (f - g)
  simpa only [hc, norm_zero, mul_zero] using hn

/-- The functional representation of `FBL L` as continuous functions on `Dual L` preserves the order. -/
theorem le_iff_repr_le {L : Type u} [Lattice L] [Nonempty L] (f g : FBL L) :
    f ≤ g ↔ ∀ φ, repr f φ ≤ repr g φ := by
  constructor
  · intro h φ
    exact (VecLatHom.ofIsVecLatHom _ (repr_isVecLatHom φ)).monotone h
  · intro h
    apply sup_eq_right.mp
    apply repr_injective
    funext φ
    rw [(repr_isVecLatHom φ).map_sup']
    exact sup_eq_right.mpr (h φ)

/-- The bounded lattice map `delta` mapping elements of `L` to generators in `FBL L` is injective. -/
theorem delta_injective {L : Type u} [DistribLattice L] :
    Function.Injective (delta : L → FBL L) := by
  intro x y hxy
  let : Nonempty L := ⟨x⟩
  have hle : ∀ a b : L, delta a = delta b → b ≤ a := by
    intro a b hab
    by_contra h
    obtain ⟨φ, ha, hb, hφ⟩ := exists_separating_latticeHom a b h
    let ψ : Dual L := ⟨φ, φ.map_sup', φ.map_inf', fun z => by
      rw [abs_of_nonneg (hφ z).1]
      exact (hφ z).2⟩
    have heq := congrArg (fun f : FBL L => repr f ψ) hab
    simp only [repr_delta] at heq
    change φ a = φ b at heq
    rw [ha, hb] at heq
    norm_num at heq
  exact le_antisymm (hle y x hxy.symm) (hle x y hxy)

/-- Every `f` in the sublattice generated by the canonical generators lies in the vector sublattice
generated by finitely many canonical generators. -/
theorem FVL_finite_support {L : Type u} [Lattice L] [Nonempty L]
    (f : FBL L) (hf : f ∈ FVL L) :
    ∃ A : Finset L, f ∈ VectorSublattice.generated (delta '' (A : Set L)) := by
  classical
  change f ∈ (VectorSublattice.generated (Set.range (delta : L → FBL L)) : Set (FBL L)) at hf
  rw [LLexpr.generated_eq_iUnion_combinations] at hf
  simp only [Set.mem_iUnion] at hf
  obtain ⟨n, x, hx⟩ := hf
  choose z hz using fun i => (x i).property
  refine ⟨Finset.univ.image z, ?_⟩
  have hgen : f ∈ VectorSublattice.generated (Set.range ((Subtype.val : Set.range
      (delta : L → FBL L) → FBL L) ∘ x)) := by
    change f ∈ (VectorSublattice.generated (Set.range ((Subtype.val : Set.range
      (delta : L → FBL L) → FBL L) ∘ x)) : Set (FBL L))
    rwa [LLexpr.generated_range_eq_combinations]
  apply VectorSublattice.generated_le (Y := VectorSublattice.generated
    (delta '' (↑(Finset.univ.image z) : Set L))) ?_ hgen
  rintro _ ⟨i, rfl⟩
  exact VectorSublattice.subset_generated _ ⟨z i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
    hz i⟩

/-- Every `f : FBL L` lies in the closed vector sublattice generated by a countable subset of the generators. -/
theorem countable_support {L : Type u} [Lattice L] [Nonempty L] (f : FBL L) :
    ∃ A : Set L, A.Countable ∧
      f ∈ (VectorSublattice.generated (delta '' A)).topologicalClosure := by
  classical
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp ((dense_FVL L) f)
  choose A hA using fun n => FVL_finite_support (v n) (hv n)
  let B : Set L := ⋃ n, (A n : Set L)
  refine ⟨B, Set.countable_iUnion fun n => (A n).countable_toSet, ?_⟩
  change f ∈ closure (VectorSublattice.generated (delta '' B) : Set (FBL L))
  apply mem_closure_of_tendsto hvlim
  exact Filter.Eventually.of_forall fun n =>
    VectorSublattice.generated_le (Y := VectorSublattice.generated (delta '' B))
      (fun _ hx => by
        obtain ⟨x, hx, rfl⟩ := hx
        exact VectorSublattice.subset_generated _ ⟨x, Set.mem_iUnion.mpr ⟨n, hx⟩, rfl⟩) (hA n)

/-- If two elements of `Dual L` agree on a subset `A` of the lattice `L`, then for every `f : FBL L`
in the closed vector sublattice generated by `A`, the representation `repr f` coincides on both
elements. -/
theorem repr_eq_of_agree_on_generatedClosure {L : Type u} [Lattice L] [Nonempty L]
    (f : FBL L) (A : Set L)
    (hf : f ∈ (VectorSublattice.generated (delta '' A)).topologicalClosure)
    (φ ψ : Dual L) (h : ∀ x ∈ A, φ.val x = ψ.val x) : repr f φ = repr f ψ := by
  let S : VectorSublattice (FBL L) := {
    carrier := {g | repr g φ = repr g ψ}
    zero_mem' := by change evalCLM φ 0 = evalCLM ψ 0; simp
    add_mem' := fun hx hy => by
      simp only [Set.mem_ofPred_eq, repr, map_add] at *
      rw [hx, hy]
    smul_mem' := fun c _ hx => by
      simp only [Set.mem_ofPred_eq, repr, map_smul] at *
      rw [hx]
    sup_mem' := fun hx hy => by
      change repr (_ ⊔ _) φ = repr (_ ⊔ _) ψ
      rw [(repr_isVecLatHom φ).map_sup', (repr_isVecLatHom ψ).map_sup', hx, hy] }
  have hgen : (VectorSublattice.generated (delta '' A) : Set (FBL L)) ⊆ S := by
    apply VectorSublattice.generated_le
    rintro _ ⟨x, hx, rfl⟩
    change repr (delta x) φ = repr (delta x) ψ
    simpa only [repr_delta] using h x hx
  exact closure_minimal hgen (isClosed_eq (evalCLM φ).continuous (evalCLM ψ).continuous) hf

/-- For every `f : FBL L`, the functional representation depends on at most countably many generating coordinates. -/
theorem countable_coordinate_dependence {L : Type u} [Lattice L] [Nonempty L]
    (f : FBL L) : ∃ A : Set L, A.Countable ∧ ∀ φ ψ : Dual L,
      (∀ x ∈ A, φ.val x = ψ.val x) → repr f φ = repr f ψ := by
  obtain ⟨A, hA, hf⟩ := countable_support f
  exact ⟨A, hA, repr_eq_of_agree_on_generatedClosure f A hf⟩

/-- For every positively homogeneous function `f : Dual L → ℝ`, and `φ ψ : Dual L`, there is `g : FBL L`
whose functional representation satisfies `repr g φ = f φ` and `repr g ψ = f ψ`. -/
theorem exists_repr_interpolating_pair {L : Type u} [Lattice L] [Nonempty L]
    (f : Dual L → ℝ) (hh : PositivelyHomogeneous f) (φ ψ : Dual L) :
    ∃ g : FBL L, repr g φ = f φ ∧ repr g ψ = f ψ := by
  classical
  have hfzero (θ : Dual L) (hθ : ∀ x, θ.val x = 0) : f θ = 0 := by
    have h := hh 0 (le_refl 0) θ θ (fun x => by simp [hθ x])
    simpa only [zero_mul] using h
  by_cases hφ : ∀ x, φ.val x = 0
  · by_cases hψ : ∀ x, ψ.val x = 0
    · exact ⟨0, by simp [hfzero φ hφ, hfzero ψ hψ]⟩
    · obtain ⟨a, ha⟩ := not_forall.mp hψ
      refine ⟨(f ψ / ψ.val a) • delta a, ?_, ?_⟩
      · simp [repr_delta, hφ a, hfzero φ hφ]
      · simp [repr_delta, div_mul_cancel₀ _ ha]
  · obtain ⟨a, ha⟩ := not_forall.mp hφ
    let z : FBL L := (φ.val a)⁻¹ • delta a
    let r : ℝ := ψ.val a / φ.val a
    have hzφ : repr z φ = 1 := by simp [z, repr_delta, ha]
    have hzψ : repr z ψ = r := by simp [z, r, repr_delta, div_eq_mul_inv, mul_comm]
    by_cases hdep : ∀ x, ψ.val x = r * φ.val x
    · by_cases hr : 0 ≤ r
      · refine ⟨f φ • z, by simp [hzφ], ?_⟩
        rw [repr_smul, hzψ, hh r hr φ ψ hdep, mul_comm]
      · have hrneg : r < 0 := lt_of_not_ge hr
        refine ⟨f φ • (z ⊔ 0) + (f ψ / (-r)) • ((-z) ⊔ 0), ?_, ?_⟩
        · simp [hzφ]
        · simp only [repr_add, repr_smul, repr_sup, repr_zero, repr_neg, hzψ]
          rw [sup_eq_right.mpr hrneg.le, sup_eq_left.mpr (neg_nonneg.mpr hrneg.le)]
          rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hrneg))]
    · obtain ⟨b, hb⟩ := not_forall.mp hdep
      let w : FBL L := delta b - (φ.val b) • z
      let d : ℝ := ψ.val b - φ.val b * r
      have hd : d ≠ 0 := by simpa [d, sub_eq_zero, mul_comm] using hb
      have hwφ : repr w φ = 0 := by simp [w, repr_delta, hzφ]
      have hwψ : repr w ψ = d := by simp [w, d, repr_delta, hzψ]
      refine ⟨f φ • z + ((f ψ - f φ * r) / d) • w, ?_, ?_⟩
      · simp [hzφ, hwφ]
      · simp only [repr_add, repr_smul, hzψ, hwψ, div_mul_cancel₀ _ hd]
        ring

/-- Every continuous positively homogeneous function on `Dual L` is the functional representation of
some element of `FBL L`. -/
theorem exists_repr_of_continuous_homogeneous {L : Type u} [DistribLattice L]
    [Nonempty L] (f : Dual L → ℝ) (hc : Continuous f) (hh : PositivelyHomogeneous f) :
    ∃ g : FBL L, repr g = f := by
  let R : FBL L →L[ℝ] C(Dual L, ℝ) := reprContinuousLinearMap
  have hanti : AntilipschitzWith 2 R := by
    apply AntilipschitzWith.of_le_mul_dist
    intro g h
    simp only [dist_eq_norm, ← map_sub, NNReal.coe_ofNat]
    exact norm_le_two_norm_asContinuousFunction (g - h)
  have hclosed : IsClosed (Set.range R) := hanti.isClosed_range R.uniformContinuous
  have happrox : (⟨f, hc⟩ : C(Dual L, ℝ)) ∈ closure (Set.range R) := by
    refine mem_closure_of_pairwise_interpolation (Set.range R) ⟨R 0, 0, rfl⟩ ?_ ?_ ⟨f, hc⟩ ?_
    · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
      exact ⟨g ⊓ h, ContinuousMap.ext (repr_inf g h)⟩
    · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
      exact ⟨g ⊔ h, ContinuousMap.ext (repr_sup g h)⟩
    · intro φ ψ
      obtain ⟨g, hgφ, hgψ⟩ := exists_repr_interpolating_pair f hh φ ψ
      exact ⟨R g, ⟨g, rfl⟩, hgφ, hgψ⟩
  rw [hclosed.closure_eq] at happrox
  obtain ⟨g, hg⟩ := happrox
  exact ⟨g, congrArg (fun h : C(Dual L, ℝ) => (h : Dual L → ℝ)) hg⟩

end FBLOverLattice
