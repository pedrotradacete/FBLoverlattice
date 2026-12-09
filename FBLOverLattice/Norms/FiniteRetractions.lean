import FBLOverLattice.Norms.Finite

/-! Exact norm identities from finite retractions fixing the generators of each expression. -/

noncomputable section

open scoped ENNReal BigOperators

namespace FBLOverLattice

/-- Every finite set is fixed by a lattice endomorphism with finite range. -/
def FiniteLatticeRetractions (L : Type*) [Lattice L] : Prop :=
  ∀ (n : ℕ) (x : Fin n → L), ∃ r : LatticeHom L L,
    (Set.range r).Finite ∧ ∀ i, r (x i) = x i

/-- Representing a lattice expression in canonical generators evaluates the same
expression on the scalar values of the character. -/
theorem repr_lattice_expression {L : Type*} [Lattice L] [Nonempty L]
    {n : ℕ} (x : Fin n → L) (t : LLexpr n) (φ : Dual L) :
    repr (LLexpr.eval (fun i => delta (x i)) t) φ =
      LLexpr.eval (fun i => φ.val (x i)) t := by
  have h := LLexpr.map_eval
    (VecLatHom.ofIsVecLatHom (evalCLM φ) (repr_isVecLatHom φ))
    (fun i => delta (x i)) t
  change repr (LLexpr.eval (fun i => delta (x i)) t) φ =
    LLexpr.eval (fun i => repr (delta (x i)) φ) t at h
  simpa only [repr_delta] using h

/-- A lattice expression satisfies the reverse norm inequality whenever its
finitely many generators are fixed by a factorization through a finite lattice. -/
theorem norm_le_freeNorm_of_finite_factor
    {L K : Type*} [Lattice L] [Nonempty L] [Lattice K] [Fintype K] [Nonempty K]
    (r : LatticeHom L K) (j : LatticeHom K L)
    {n : ℕ} (x : Fin n → L) (hx : ∀ i, j (r (x i)) = x i) (t : LLexpr n) :
    ‖LLexpr.eval (fun i => delta (x i)) t‖ ≤
      freeNorm (repr (LLexpr.eval (fun i => delta (x i)) t)) := by
  let f : FBL L := LLexpr.eval (fun i => delta (x i)) t
  let g : FBL K := LLexpr.eval (fun i => delta (r (x i))) t
  let T : LatticeHom K (FBL L) := delta.comp j
  let hT : IsBoundedMap T := ⟨1, fun y => norm_delta_le_one (j y)⟩
  let S := lift T hT
  have hS : ‖S‖ ≤ 1 := by
    rw [norm_lift T hT]
    exact ciSup_le fun y => norm_delta_le_one (j y)
  have hSg : S g = f := by
    have heval := LLexpr.map_eval (VecLatHom.ofIsVecLatHom S (lift_isVecLatHom T hT))
      (fun i => delta (r (x i))) t
    change S g = LLexpr.eval (fun i => S (delta (r (x i)))) t at heval
    rw [heval]
    change LLexpr.eval (fun i => lift T hT (delta (r (x i)))) t = f
    simp only [lift_delta, T, LatticeHom.comp_apply, hx]
    rfl
  have hfree : freeENorm (repr g) ≤ freeENorm (repr f) := by
    refine iSup_le fun m => iSup_le fun φ => iSup_le fun hφ => ?_
    let ψ : Fin m → Dual L := fun i =>
      ⟨(dualHom (φ i)).comp r,
        ((dualHom (φ i)).comp r).map_sup',
        ((dualHom (φ i)).comp r).map_inf',
        fun y => (φ i).property.2.2 (r y)⟩
    have hψ : Admissible ψ := fun y => hφ (r y)
    have heval (i : Fin m) : repr g (φ i) = repr f (ψ i) := by
      dsimp [f, g]
      rw [repr_lattice_expression, repr_lattice_expression]
      rfl
    simp_rw [heval]
    exact le_iSup_of_le m (le_iSup_of_le ψ (le_iSup_of_le hψ le_rfl))
  calc
    ‖f‖ = ‖S g‖ := congrArg norm hSg.symm
    _ ≤ ‖g‖ := by simpa only [one_mul] using S.le_of_opNorm_le hS g
    _ = freeNorm (repr g) := norm_eq_freeNorm_finite g
    _ ≤ freeNorm (repr f) := ENNReal.toReal_mono (repr_freeENorm_ne_top f) hfree

/-- Finite-range lattice retractions reduce every expression to the established finite case. -/
theorem norm_eq_freeNorm_of_finite_retractions {L : Type*} [Lattice L] [Nonempty L]
    (h : FiniteLatticeRetractions L) (f : FBL L) : ‖f‖ = freeNorm (repr f) := by
  classical
  apply norm_eq_freeNorm_of_FVL
  intro g hg
  obtain ⟨n, x, t, rfl⟩ := exists_FVL_expression g hg
  obtain ⟨r, hr, hx⟩ := h n x
  let K := Sublattice.LatticeHom.range r
  let : Finite K := hr.to_subtype
  let : Fintype K := Fintype.ofFinite K
  let q : LatticeHom L K := {
    toFun := fun y => ⟨r y, y, rfl⟩
    map_sup' := fun a b => Subtype.ext (map_sup r a b)
    map_inf' := fun a b => Subtype.ext (map_inf r a b) }
  let j : LatticeHom K L := {
    toFun := Subtype.val
    map_sup' := fun _ _ => rfl
    map_inf' := fun _ _ => rfl }
  let : Nonempty K := ⟨q (Classical.arbitrary L)⟩
  exact norm_le_freeNorm_of_finite_factor q j x hx t

end FBLOverLattice
