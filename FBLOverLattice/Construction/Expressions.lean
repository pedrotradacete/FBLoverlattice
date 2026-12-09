import FBLOverLattice.Construction.Basic
import FBLOverLattice.Norms.LatticeExpressions

/-! # Finite expressions and scalar norm bounds for the algebraic free lattice -/

noncomputable section

namespace FBLOverLattice

/-- Every algebraically generated element is the value of a finite lattice-linear
expression in canonical generators, using BanLat's expression representation. -/
theorem exists_FVL_expression {L : Type*} [Lattice L] (f : FBL L) (hf : f ∈ FVL L) :
    ∃ (n : ℕ) (x : Fin n → L) (t : LLexpr n), LLexpr.eval (fun i => delta (x i)) t = f := by
  classical
  change f ∈ (VectorSublattice.generated (Set.range (delta : L → FBL L)) : Set (FBL L)) at hf
  rw [LLexpr.generated_eq_iUnion_combinations] at hf
  simp only [Set.mem_iUnion, LLexpr.combinations, Set.mem_range] at hf
  obtain ⟨n, y, t, ht⟩ := hf
  choose x hx using fun i : Fin n => (y i).2
  refine ⟨n, x, t, ?_⟩
  have hy : (fun i => delta (x i)) = (fun i => (y i : FBL L)) := funext hx
  rwa [hy]

/-- For a finite lattice expression, a uniform bound on all scalar lattice
evaluations bounds its quotient norm by twice that constant. -/
theorem FVL_norm_le_twice_scalar_bound {L : Type*} [Lattice L] [Nonempty L]
    (f : FBL L) (hf : f ∈ FVL L) (C : ℝ)
    (hC : ∀ (φ : LatticeHom L ℝ) (hφ : ∀ x, |φ x| ≤ 1),
      |lift φ ⟨1, fun x => by simpa only [Real.norm_eq_abs] using hφ x⟩ f| ≤ C) :
    ‖f‖ ≤ 2 * C := by
  obtain ⟨n, x, t, rfl⟩ := exists_FVL_expression f hf
  obtain ⟨φ, hφ, hnorm⟩ := lattice_expression_norm_detect delta norm_delta_le_one x t
  let hb : IsBoundedMap φ := ⟨1, fun x => by simpa only [Real.norm_eq_abs] using hφ x⟩
  have heval : lift φ hb (LLexpr.eval (fun i => delta (x i)) t) =
      LLexpr.eval (fun i => φ (x i)) t := by
    have h := LLexpr.map_eval (VecLatHom.ofIsVecLatHom (lift φ hb) (lift_isVecLatHom φ hb))
      (fun i => delta (x i)) t
    change lift φ hb (LLexpr.eval (fun i => delta (x i)) t) =
      LLexpr.eval (fun i => lift φ hb (delta (x i))) t at h
    simpa only [lift_delta] using h
  have hbound := hC φ hφ
  rw [heval] at hbound
  exact hnorm.trans (mul_le_mul_of_nonneg_left hbound (by norm_num))

end FBLOverLattice
