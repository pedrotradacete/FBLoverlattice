import BanLat.OrderDense
import BanLat.Examples.CofK.Basic

/-! # Order approximation in dense vector sublattices of continuous functions -/

noncomputable section
universe v
namespace FBLOverLattice

/-- Approximation lemma used to prove Lemma 4.7: a dense vector sublattice of `C(K)` containing the
constants approximates each nonnegative continuous function from below by a nonnegative element,
uniformly to any precision. -/
theorem exists_approximation_below {K : Type v} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (S : VectorSublattice C(K, ℝ))
    (hd : Dense (S : Set C(K, ℝ))) (hc : ∀ c : ℝ, ContinuousMap.const K c ∈ S)
    (f : C(K, ℝ)) (hf : 0 ≤ f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g ∈ S, 0 ≤ g ∧ g ≤ f ∧ ∀ x, f x - ε < g x := by
  obtain ⟨u, hu, huf⟩ := hd.exists_dist_lt f (half_pos hε)
  have hp : ∀ x, |f x - u x| < ε / 2 := fun x =>
    (show |f x - u x| ≤ dist f u from ContinuousMap.dist_apply_le_dist (f := f) (g := u) x).trans_lt huf
  refine ⟨(u - ContinuousMap.const K (ε / 2)) ⊔ 0,
    S.sup_mem (S.sub_mem hu (hc _)) S.zero_mem, le_sup_right, ?_, ?_⟩
  · exact sup_le (fun x => by simpa using (abs_lt.mp (hp x)).1.le) hf
  · intro x
    refine lt_of_lt_of_le ?_ (le_max_left (u x - ε / 2) 0)
    linarith [(abs_lt.mp (hp x)).2]

/-- Lemma 4.7: every nonnegative `f` in `C(K)` is the supremum of the
nonnegative elements below it in a dense vector sublattice containing the constants. -/
theorem isLUB_of_dense_constants {K : Type v} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (S : VectorSublattice C(K, ℝ))
    (hd : Dense (S : Set C(K, ℝ))) (hc : ∀ c : ℝ, ContinuousMap.const K c ∈ S)
    (f : C(K, ℝ)) (hf : 0 ≤ f) :
    IsLUB {g : C(K, ℝ) | g ∈ S ∧ 0 ≤ g ∧ g ≤ f} f := by
  refine ⟨fun g hg => hg.2.2, fun u hu x => ?_⟩
  by_contra h
  obtain ⟨g, hg, hg0, hgf, hgx⟩ :=
    exists_approximation_below S hd hc f hf (f x - u x) (sub_pos.mpr (lt_of_not_ge h))
  exact (not_lt_of_ge (hu ⟨hg, hg0, hgf⟩ x)) (by simpa using hgx x)

/-- Lemma 4.7 (`lem:order-dense`): a norm-dense vector sublattice of `C(K)`
containing all constants is order dense. -/
theorem orderDense_of_dense_constants {K : Type v} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (S : VectorSublattice C(K, ℝ))
    (hd : Dense (S : Set C(K, ℝ)))
    (hc : ∀ c : ℝ, ContinuousMap.const K c ∈ S) : S.IsOrderDense := by
  intro f hf
  by_contra h
  apply (not_le_of_gt hf) ((isLUB_of_dense_constants S hd hc f hf.le).2 ?_)
  exact fun g hg => Classical.byContradiction fun hn =>
    h ⟨g, hg.1, lt_of_le_not_ge hg.2.1 hn, hg.2.2⟩

end FBLOverLattice
