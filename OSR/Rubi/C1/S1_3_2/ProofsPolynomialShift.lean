module

public import OSR.Rubi.C1.S1_3_2.Stated3
public import OSR.Toolkit.InverseSubstitution
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolynomialReduction
public import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.3.2: shifts that remove a term of a polynomial -/

namespace OSR.Rubi.S1_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_substitution [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning) :
    AntiderivSubstHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals rule4.substs := by
  refine L.subst_inverse fun env hc t hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero,
    CondF, List.mem_singleton, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  refine ⟨fun v => v + -1 * I.ext.fn "S" [env "a", env "d", env "b", env "e", env "c"], fun s => s + I.ext.fn "S" [env "a", env "d", env "b", env "e", env "c"], 1, 1, (hasDerivAt_id' t).add_const _, by fun_prop, by ring,
    fun v => rfl, fun v _ => hc.2.1.1.1, fun s h => ?_, ?_, fun v _ Φ => (one_mul _).symm⟩
  · simp only [hc.2.1.1.1, true_and, and_true]
    exact h
  · simp only [show ∀ u : 𝕜, t + -1 * u + u = t from fun u => by ring, one_mul, mul_one]

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
    fun E hE => rule4_substitution (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule4.heads]) _ rfl)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
    fun E hE => rule4_substitution (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule4.heads]) _ rfl)⟩

theorem rule5_substitution [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning) :
    AntiderivSubstHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals rule5.substs := by
  refine L.subst_inverse fun env hc t hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero,
    CondF, List.mem_singleton, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  refine ⟨fun v => v + -1 * I.ext.fn "S" [env "a", env "d", env "b", env "e"], fun s => s + I.ext.fn "S" [env "a", env "d", env "b", env "e"], 1, 1, (hasDerivAt_id' t).add_const _, by fun_prop, by ring,
    fun v => rfl, fun v _ => hc.2.1.1.1, fun s h => ?_, ?_, fun v _ Φ => (one_mul _).symm⟩
  · simp only [hc.2.1.1.1, true_and, and_true]
    exact h
  · simp only [show ∀ u : 𝕜, t + -1 * u + u = t from fun u => by ring, one_mul, mul_one]

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
    fun E hE => rule5_substitution (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule5.heads]) _ rfl)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
    fun E hE => rule5_substitution (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule5.heads]) _ rfl)⟩

end OSR.Rubi.S1_3_2
