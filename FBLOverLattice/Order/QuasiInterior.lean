import FBLOverLattice.Representation.FunctionModel
import FBLOverLattice.Representation.EndpointBounds
import BanLat.QuasiInteriorPoint
import Mathlib.Topology.UniformSpace.Dini

/-! # Quasi-interior points and strictly positive homogeneous functions -/

noncomputable section
open scoped Topology
open Filter
namespace FBLOverLattice

/-- Strict positivity step in the forward proof of Theorem 6.1: a quasi-interior point evaluates
strictly positively at every nonzero character, since its dense principal ideal cannot lie in a
nonzero evaluation kernel. -/
theorem quasiInterior_repr_strictly_positive {L : Type*} [Lattice L] [Nonempty L]
    (u : FBL L) (hu : QuasiInteriorPoint u) (φ : Dual L) (hφ : φ ≠ zeroDual L) :
    0 < repr u φ := by
  have hnonneg : 0 ≤ repr u φ := by
    simpa only [repr_zero] using (le_iff_repr_le 0 u).mp hu.1 φ
  by_contra hn
  have huz : repr u φ = 0 := le_antisymm (le_of_not_gt hn) hnonneg
  have hideal : (OrderIdeal.principal u : Set (FBL L)) ⊆ {g | repr g φ = 0} := by
    intro g hg
    obtain ⟨c, hc, hgc⟩ := hg
    have h := (le_iff_repr_le _ _).mp hgc φ
    simp only [repr_abs, repr_smul, huz, abs_zero, mul_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  have hclosed : IsClosed {g : FBL L | repr g φ = 0} :=
    isClosed_eq (evalCLM φ).continuous continuous_const
  apply hφ
  apply Subtype.ext
  funext x
  have h := closure_minimal hideal hclosed (hu.2 (delta x))
  exact (repr_delta x φ).symm.trans h

/-- Uniform convergence of represented functions implies convergence in the
quotient norm, using the reverse norm estimate with constant two. -/
theorem tendsto_of_asContinuousFunction_tendsto {L : Type*} [Lattice L] [Nonempty L]
    (v : ℕ → FBL L) (f : FBL L)
    (h : Tendsto (fun n => asContinuousFunction (v n)) atTop (𝓝 (asContinuousFunction f))) :
    Tendsto v atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hdiff : asContinuousFunction (v n - f) = asContinuousFunction (v n) - asContinuousFunction f :=
    ContinuousMap.ext (repr_sub (v n) f)
  have hb := norm_le_two_norm_asContinuousFunction (v n - f)
  rw [hdiff] at hb
  have hc := hN n hn
  rw [dist_eq_norm] at hc ⊢
  linarith

/-- Strict positivity criterion used in the converse proof of Theorem 6.1: a nonnegative element
strictly positive at every nonzero character is quasi-interior: its increasing truncations
converge uniformly, hence in quotient norm. -/
theorem quasiInterior_of_repr_strictly_positive {L : Type*} [Lattice L] [Nonempty L]
    (u : FBL L) (hu : 0 ≤ u)
    (hp : ∀ φ : Dual L, φ ≠ zeroDual L → 0 < repr u φ) : QuasiInteriorPoint u := by
  apply quasiInteriorPoint_iff_tendsto_inf.mpr
  refine ⟨hu, fun f hf => ?_⟩
  apply tendsto_of_asContinuousFunction_tendsto
  apply ContinuousMap.tendsto_of_monotone_of_pointwise
  · intro n m hnm φ
    change repr (f ⊓ (n : ℝ) • u) φ ≤ repr (f ⊓ (m : ℝ) • u) φ
    rw [repr_inf, repr_inf, repr_smul, repr_smul]
    exact min_le_min_left _ (mul_le_mul_of_nonneg_right (by exact_mod_cast hnm)
      (by simpa only [repr_zero] using (le_iff_repr_le 0 u).mp hu φ))
  · intro φ
    by_cases hz : φ = zeroDual L
    · subst φ
      simp only [asContinuousFunction, ContinuousMap.coe_mk, repr_zeroDual]
      exact tendsto_const_nhds
    · have huφ := hp φ hz
      obtain ⟨N, hN⟩ := exists_nat_ge (repr f φ / repr u φ)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      change repr f φ = repr (f ⊓ (n : ℝ) • u) φ
      rw [repr_inf, repr_smul]
      symm
      apply min_eq_left
      exact (div_le_iff₀ huφ).mp (hN.trans (by exact_mod_cast hn))

/-- Rewrite the positive dyadic weights as a geometric sequence to prove summability. -/
private theorem series_coefficient (n : ℕ) :
    (2 : ℝ) ^ (-(n + 1 : ℤ)) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
  simp [zpow_neg, zpow_add₀, zpow_natCast, inv_pow, one_div]

/-- Series convergence in the converse proof of Theorem 6.1: the dyadically weighted series of
generator moduli converges absolutely, since every canonical generator has norm at most one. -/
theorem summable_generator_series {L : Type*} [Lattice L] (s : ℕ → L) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (-(n + 1 : ℤ)) • |delta (s n)|) := by
  have hc : Summable (fun n : ℕ => (2 : ℝ) ^ (-(n + 1 : ℤ))) := by
    simp_rw [series_coefficient]
    exact Summable.mul_left _ (summable_geometric_of_norm_lt_one (by norm_num))
  apply Summable.of_norm_bounded hc
  intro n
  rw [norm_smul, norm_abs_eq_norm, Real.norm_of_nonneg (le_of_lt (zpow_pos (by norm_num) _))]
  exact (mul_le_mul_of_nonneg_left (norm_delta_le_one (s n))
    (le_of_lt (zpow_pos (by norm_num) _))).trans_eq (mul_one _)

/-- Quasi-interior point construction in the converse proof of Theorem 6.1: a sequence of lattice
elements detecting every nonzero character produces a quasi-interior point by summing their
moduli with positive dyadic weights. -/
theorem quasiInterior_generator_series {L : Type*} [Lattice L] [Nonempty L]
    (s : ℕ → L) (h : ∀ φ : Dual L, φ ≠ zeroDual L → ∃ n, φ.val (s n) ≠ 0) :
    QuasiInteriorPoint (∑' n : ℕ, (2 : ℝ) ^ (-(n + 1 : ℤ)) • |delta (s n)|) := by
  have hnonneg (n : ℕ) : (0 : FBL L) ≤ (2 : ℝ) ^ (-(n + 1 : ℤ)) • |delta (s n)| :=
    smul_nonneg (le_of_lt (zpow_pos (by norm_num) _)) (abs_nonneg _)
  apply quasiInterior_of_repr_strictly_positive _ (tsum_nonneg hnonneg)
  intro φ hφ
  obtain ⟨n, hn⟩ := h φ hφ
  have hle := (summable_generator_series s).le_tsum n (fun i _ => hnonneg i)
  have heval := (le_iff_repr_le _ _).mp hle φ
  simp only [repr_smul, repr_abs, repr_delta] at heval
  exact (mul_pos (zpow_pos (by norm_num) _) (abs_pos.mpr hn)).trans_le heval

/-- Theorem 6.1 (`thm:quasi-interior-fbl`): the free lattice has a quasi-interior point exactly when
a countable subset of its generators detects every nonzero scalar character. -/
theorem exists_quasiInterior_iff_countable_separating {L : Type*} [Lattice L] [Nonempty L] :
    (∃ u : FBL L, QuasiInteriorPoint u) ↔
      ∃ S : Set L, S.Countable ∧ ∀ φ : Dual L,
        φ ≠ zeroDual L → ∃ s ∈ S, φ.val s ≠ 0 := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨A, hA, hdep⟩ := countable_coordinate_dependence u
    refine ⟨A, hA, fun φ hφ => ?_⟩
    by_contra hn
    push Not at hn
    have heq := hdep φ (zeroDual L) (by simpa only [zeroDual] using hn)
    rw [repr_zeroDual] at heq
    exact (ne_of_gt (quasiInterior_repr_strictly_positive u hu φ hφ)) heq
  · rintro ⟨S, hS, hsep⟩
    have hne : S.Nonempty := by
      let φ := constantDual L 1 (by norm_num)
      have hφ : φ ≠ zeroDual L := by
        intro h
        have hv := congrArg (fun ψ : Dual L => ψ.val (Classical.choice ‹Nonempty L›)) h
        norm_num [φ, constantDual, zeroDual] at hv
      obtain ⟨s, hs, _⟩ := hsep φ hφ
      exact ⟨s, hs⟩
    obtain ⟨s, hs⟩ := hS.exists_eq_range hne
    refine ⟨_, quasiInterior_generator_series s ?_⟩
    intro φ hφ
    obtain ⟨x, hx, hxφ⟩ := hsep φ hφ
    rw [hs] at hx
    obtain ⟨n, rfl⟩ := hx
    exact ⟨n, hxφ⟩

/-- Clipping a real number to `[-b, b]` equals the difference of its positive
and negative parts truncated at `b`, for `b ≥ 0`. -/
private theorem real_symmetric_truncation (x b : ℝ) (hb : 0 ≤ b) :
    max (min x b) (-b) = min (max x 0) b - min (max (-x) 0) b := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Truncation convergence in the converse proof of Theorem 6.1: clipping an element between
`-n • u` and `n • u` converges to it in norm when the nonnegative element `u` is strictly positive
at every nonzero character. -/
theorem symmetric_truncation_tendsto {L : Type*} [Lattice L] [Nonempty L]
    (u : FBL L) (hu : 0 ≤ u)
    (hp : ∀ φ : Dual L, φ ≠ zeroDual L → 0 < repr u φ) (f : FBL L) :
    Tendsto (fun n : ℕ => (f ⊓ (n : ℝ) • u) ⊔ (-(n : ℝ) • u)) atTop (𝓝 f) := by
  have hq := quasiInterior_of_repr_strictly_positive u hu hp
  have hconv := (quasiInteriorPoint_iff_tendsto_inf.mp hq).2
  have heq (n : ℕ) : (f ⊓ (n : ℝ) • u) ⊔ (-(n : ℝ) • u) =
      (f⁺ ⊓ (n : ℝ) • u) - (f⁻ ⊓ (n : ℝ) • u) := by
    apply repr_injective
    funext φ
    simp only [repr_sup, repr_inf, repr_sub, posPart_def, negPart_def,
      repr_sup, repr_zero, repr_neg, repr_smul, neg_mul]
    exact real_symmetric_truncation _ _
      (mul_nonneg (Nat.cast_nonneg n) (by
        simpa only [repr_zero] using (le_iff_repr_le 0 u).mp hu φ))
  simp_rw [heq]
  simpa only [posPart_sub_negPart] using
    (hconv f⁺ (posPart_nonneg f)).sub (hconv f⁻ (negPart_nonneg f))

end FBLOverLattice
