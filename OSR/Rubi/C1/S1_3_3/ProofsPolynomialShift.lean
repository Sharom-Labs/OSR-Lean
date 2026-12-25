module

public import OSR.Rubi.C1.S1_3_3.Stated3
public import OSR.Rubi.C1.S1_3_3.Stated4
public import OSR.Toolkit.InverseSubstitution
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolynomialReduction
public import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.3.3: shifts that remove a term of a polynomial -/

namespace OSR.Rubi.S1_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule8_substitution [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivSubstHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals rule8.substs := by
  refine L.subst_inverse fun env hc t hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero,
    CondF, List.mem_singleton, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  obtain ⟨-, hc⟩ := hc
  have hc' := And.intro hc.1 (And.intro hc.2.1 (hc.2.2.elim id (L.pow.ne_zero _ _)))
  have hpw := (L.int_pow (e := -1) (-1) hc'.2.2 (by push_cast; ring) (zpow_neg_one _)).2
  simp only [hpw]
  generalize hS : I.ext.bind _ _ _ * (_)⁻¹ = S at *
  refine ⟨fun v => v + S, fun s => s + -1 * S, 1, 1, (hasDerivAt_id' t).add_const _, by fun_prop, by ring,
    fun v => rfl, fun v _ => hc', fun s h => ?_, ?_, fun v _ Φ => (one_mul _).symm⟩
  · simp only [hc'.1.1, hc'.1.2, hc'.2.1, hc'.2.2, true_or, not_false_eq_true, true_and, and_true]
    exact h
  · simp only [show ∀ u : 𝕜, t + u + -1 * u = t from fun u => by ring, one_mul, mul_one]

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
    fun E hE => rule8_substitution (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule8.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule8.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule8.heads]) _ rfl)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
    fun E hE => rule8_substitution (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule8.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule8.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule8.heads]) _ rfl)⟩

theorem rule11_substitution [CharZero 𝕜] (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivSubstHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals rule11.substs := by
  refine L.subst_inverse fun env hc t hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero,
    CondF, List.mem_singleton, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  obtain ⟨-, -, hc⟩ := hc
  have hc' := And.intro hc.1 (And.intro hc.2.1 (hc.2.2.elim id (L.pow.ne_zero _ _)))
  have hpw := (L.int_pow (e := -1) (-1) hc'.2.2 (by push_cast; ring) (zpow_neg_one _)).2
  simp only [hpw]
  generalize hS : I.ext.bind _ _ _ * (_)⁻¹ = S at *
  refine ⟨fun v => v + S, fun s => s + -1 * S, 1, 1, (hasDerivAt_id' t).add_const _, by fun_prop, by ring,
    fun v => rfl, fun v _ => hc', fun s h => ?_, ?_, fun v _ Φ => (one_mul _).symm⟩
  · simp only [hc'.1.1, hc'.1.2, hc'.2.1, hc'.2.2, true_or, not_false_eq_true, true_and, and_true]
    exact h
  · simp only [show ∀ u : 𝕜, t + u + -1 * u = t from fun u => by ring, one_mul, mul_one]

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
    fun E hE => rule11_substitution (Laws.realWith E)
      (hE Heads.polyQ (by simp [rule11.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule11.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule11.heads]) _ rfl)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
    fun E hE => rule11_substitution (Laws.complexWith E)
      (hE Heads.polyQ (by simp [rule11.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule11.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule11.heads]) _ rfl)⟩

end OSR.Rubi.S1_3_3
