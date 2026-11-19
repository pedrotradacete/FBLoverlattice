import BanLat.AMSpace.Characters
import FBLOverLattice.OrderUnitNorm

/-! # Completeness of principal ideals with their order-unit norm -/

noncomputable section

namespace FBLOverLattice

variable {X : Type*} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]

/-- The order-unit norm on a principal ideal of a Banach lattice is complete. -/
theorem principalGauge_complete (e : X) :
    let : NormedAddCommGroup (PrincipalGauge e) := OrderIdeal.principalNormedAddCommGroup e
    CompleteSpace (PrincipalGauge e) := by
  let : NormedAddCommGroup (PrincipalGauge e) := OrderIdeal.principalNormedAddCommGroup e
  let : Lattice (PrincipalGauge e) := OrderIdeal.instLatticePrincipal e
  let : IsOrderedAddMonoid (PrincipalGauge e) := OrderIdeal.instIsOrderedAddMonoidPrincipal e
  let : NormedVectorLattice (PrincipalGauge e) := OrderIdeal.principalNormedVectorLattice e
  let val : PrincipalGauge e → X := fun x => x.1
  have hbound (x : PrincipalGauge e) : ‖val x‖ ≤ ‖e‖ * ‖x‖ := by
    change ‖x.1‖ ≤ ‖e‖ * OrderIdeal.gaugeNorm e x.1
    have heabs : |OrderIdeal.gaugeNorm e x.1 • (|e|)| =
        OrderIdeal.gaugeNorm e x.1 • |e| :=
      abs_of_nonneg (smul_nonneg (OrderIdeal.gaugeNorm_nonneg e x.1) (abs_nonneg e))
    have h := norm_le_norm_of_abs_le_abs
      ((OrderIdeal.abs_le_gaugeNorm_smul_abs e x.2).trans_eq heabs.symm)
    simpa only [norm_abs_eq_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (OrderIdeal.gaugeNorm_nonneg e x.1), mul_comm] using h
  have hcont : LipschitzWith ‖e‖₊ val := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist x.1 y.1 ≤ ‖e‖ * dist x y
    rw [dist_eq_norm, dist_eq_norm]
    exact hbound (x - y)
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (hcont.uniformContinuous.comp_cauchySeq hu)
  have hlimit {ε : ℝ} (hε : 0 < ε) :
      ∃ N, ∀ n ≥ N, |val (u n) - x| ≤ ε • |e| := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn => ?_⟩
    apply le_of_tendsto (((NormedVectorLattice.lipschitzWith_abs (X := X)).continuous.tendsto _).comp
      (tendsto_const_nhds.sub hx))
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have hnm : ‖u n - u m‖ ≤ ε := by simpa only [dist_eq_norm] using (hN n hn m hm).le
    exact (OrderIdeal.abs_le_gaugeNorm_smul_abs e (u n - u m).2).trans
      (smul_le_smul_of_nonneg_right hnm (abs_nonneg e))
  have hxmem : x ∈ OrderIdeal.principal e := by
    obtain ⟨N, hN⟩ := hlimit zero_lt_one
    have hdiff : val (u N) - x ∈ OrderIdeal.principal e := by
      apply OrderIdeal.mem_principal.mpr
      exact ⟨1, zero_le_one, by simpa using hN N le_rfl⟩
    have h := (OrderIdeal.principal e).toSubmodule.sub_mem (u N).2 hdiff
    change val (u N) - (val (u N) - x) ∈ OrderIdeal.principal e at h
    simpa only [sub_sub_cancel] using h
  let y : PrincipalGauge e := ⟨x, hxmem⟩
  refine ⟨y, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hlimit (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact (OrderIdeal.gaugeNorm_le_of_abs_le e (half_pos hε).le (hN n hn)).trans_lt
    (half_lt_self hε)

end FBLOverLattice
