import FBLOverLattice.Representation.NormEquivalence
import Mathlib.Topology.Connected.PathConnected

/-! # Affine paths in the lattice dual -/

noncomputable section
universe u
namespace FBLOverLattice

/-- Path construction in the proof of Lemma 5.2: the affine paths from a homomorphism to a constant
homomorphism. -/
def affineToConstant {L : Type u} [Lattice L] (φ : Dual L) (c : ℝ) (hc : |c| ≤ 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Dual L :=
  ⟨fun x => (1 - t) * φ.val x + t * c, by
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      dsimp
      rw [φ.property.1, mul_max_of_nonneg _ _ (sub_nonneg.mpr ht.2), max_add_add_right]
    · intro x y
      dsimp
      rw [φ.property.2.1, mul_min_of_nonneg _ _ (sub_nonneg.mpr ht.2), min_add_add_right]
    · intro x
      calc
        |(1 - t) * φ.val x + t * c| ≤ (1 - t) * |φ.val x| + t * |c| := by
          simpa only [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
            using abs_add_le ((1 - t) * φ.val x) (t * c)
        _ ≤ (1 - t) * 1 + t * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (φ.property.2.2 x) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hc ht.1)
        _ = 1 := by ring⟩

/-- Lemma 5.1: nonconstant homomorphisms exist exactly for nontrivial lattices. -/
theorem exists_nonconstant_dual_iff (L : Type u) [DistribLattice L] [Nonempty L] :
    (∃ φ : Dual L, ∃ x y : L, φ.val x ≠ φ.val y) ↔ Nontrivial L := by
  refine ⟨fun ⟨φ, x, y, h⟩ => ⟨⟨x, y, fun heq => h (congrArg φ.val heq)⟩⟩, ?_⟩
  intro h
  let := h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne L
  by_contra! hn
  exact hxy (delta_injective (repr_injective (funext fun φ => by
    simpa only [repr_delta] using hn φ x y)))

/-- Path construction in the proof of Lemma 5.2: affine interpolation with a constant, as a
continuous path in the dual. -/
def affineConstantPath {L : Type u} [Lattice L] (φ : Dual L)
    (c : ℝ) (hc : |c| ≤ 1) : Path φ (constantDual L c hc) where
  toFun t := affineToConstant φ c hc t.val t.property
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun x => (continuous_const.sub continuous_subtype_val).mul
      continuous_const |>.add (continuous_subtype_val.mul continuous_const)
  source' := by
    apply Subtype.ext
    funext x
    simp [affineToConstant]
  target' := by
    apply Subtype.ext
    funext x
    simp [affineToConstant, constantDual]

/-- Nonconstant-character step in the proof of Lemma 5.2: a nonconstant dual homomorphism can be
joined to either nonzero constant. -/
theorem joinedIn_constant_of_nonconstant {L : Type u} [Lattice L]
    (φ : Dual L) (hφ : ∃ x y : L, φ.val x ≠ φ.val y)
    (c : ℝ) (hc : |c| ≤ 1) (hc0 : c ≠ 0) :
    JoinedIn {ψ : Dual L | ψ ≠ zeroDual L} φ (constantDual L c hc) := by
  refine ⟨affineConstantPath φ c hc, fun t hz => ?_⟩
  obtain ⟨x, y, hxy⟩ := hφ
  have hx : (1 - t.val) * φ.val x + t.val * c = 0 :=
    congrArg (fun ψ : Dual L => ψ.val x) hz
  have hy : (1 - t.val) * φ.val y + t.val * c = 0 :=
    congrArg (fun ψ : Dual L => ψ.val y) hz
  have ht : 1 - t.val ≠ 0 := by
    intro h
    have ht1 : t.val = 1 := by linarith
    exact hc0 (by simpa [ht1] using hx)
  exact hxy (mul_left_cancel₀ ht (by linarith [hx, hy]))

/-- Same-sign path lemma used in the proof of Lemma 5.2: a nonzero coordinate keeps an affine path
away from zero when the endpoint constant has the same sign. -/
theorem joinedIn_constant_of_same_sign {L : Type u} [Lattice L]
    (φ : Dual L) (x : L) (c : ℝ) (hc : |c| ≤ 1) (hs : 0 < φ.val x * c) :
    JoinedIn {ψ : Dual L | ψ ≠ zeroDual L} φ (constantDual L c hc) := by
  refine ⟨affineConstantPath φ c hc, fun t hz => ?_⟩
  have hx : (1 - t.val) * φ.val x + t.val * c = 0 :=
    congrArg (fun ψ : Dual L => ψ.val x) hz
  by_cases ht : t.val = 1
  · have hc0 : c = 0 := by simpa [ht] using hx
    simp [hc0] at hs
  have hpos : 0 < (1 - t.val) * (φ.val x * c) :=
    mul_pos (sub_pos.mpr (lt_of_le_of_ne t.property.2 ht)) hs
  nlinarith [mul_nonneg t.property.1 (sq_nonneg c), congrArg (fun a : ℝ => a * c) hx]

/-- Lemma 5.2: the punctured dual is path connected. -/
theorem punctured_dual_pathConnected (L : Type u) [DistribLattice L] [Nontrivial L] :
    IsPathConnected ({φ : Dual L | φ ≠ zeroDual L}) := by
  obtain ⟨u, hu⟩ := (exists_nonconstant_dual_iff L).mpr inferInstance
  refine ⟨u, ?_, fun φ hφ => ?_⟩
  · rintro rfl
    obtain ⟨x, y, hxy⟩ := hu
    exact hxy rfl
  · have hn : ∃ x, φ.val x ≠ 0 := by
      by_contra! hn
      exact hφ (Subtype.ext (funext hn))
    obtain ⟨x, hx⟩ := hn
    rcases lt_or_gt_of_ne hx with hx | hx
    · exact (joinedIn_constant_of_nonconstant u hu (-1) (by norm_num) (by norm_num)).trans
        (joinedIn_constant_of_same_sign φ x (-1) (by norm_num) (by linarith)).symm
    · exact (joinedIn_constant_of_nonconstant u hu 1 (by norm_num) (by norm_num)).trans
        (joinedIn_constant_of_same_sign φ x 1 (by norm_num) (by simpa using hx)).symm

/-- Empty-interior assertion in the proof of Corollary 5.6: the zero set of a coordinate has empty
interior. -/
theorem coordinate_zero_empty_interior {L : Type u} [DistribLattice L] (x : L) :
    interior {φ : Dual L | φ.val x = 0} = ∅ := by
  rw [interior_eq_empty_iff_dense_compl]
  intro φ
  by_cases hx : φ.val x = 0
  swap
  · exact subset_closure hx
  let t : ℕ → ℝ := fun n => 1 / (n + 1)
  have ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨by positivity, (div_le_one (by positivity)).mpr (by simp)⟩
  let ψ : ℕ → Dual L := fun n => affineToConstant φ 1 (by norm_num) (t n) (ht n)
  have hlim : Filter.Tendsto ψ Filter.atTop (nhds φ) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro y
    change Filter.Tendsto (fun n => (1 - t n) * φ.val y + t n * 1) Filter.atTop (nhds (φ.val y))
    simpa [t] using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const (φ.val y)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const 1)
  apply mem_closure_of_tendsto hlim (Filter.Eventually.of_forall ?_)
  intro n
  change (1 - t n) * φ.val x + t n * 1 ≠ 0
  simpa [hx, t] using (show (1 : ℝ) / (n + 1) ≠ 0 from ne_of_gt (by positivity))

end FBLOverLattice
