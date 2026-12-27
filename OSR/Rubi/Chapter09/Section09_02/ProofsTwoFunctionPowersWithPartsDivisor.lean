module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_02.StatedRules005To013
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReadsDerivative
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PiecewiseLinear
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 9.2: integration by parts for piecewise linear functions -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor : CalculusRule := { rubi09_02Rule012TwoFunctionPowersReduction with
    id := "integration.rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor"
    conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
      .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
      .ne (.var "m") (.int (-1))] }

noncomputable def rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.piecewiseLinear]

theorem rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor.conditions rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor.body rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor.result rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor.integrals := by
  refine L.reductionHolds_of_hasDerivAt_one_integral fun env hc t hF => ?_
  simp only [rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor, rubi09_02Rule012TwoFunctionPowersReduction, conditionHoldsWithPowers_pred, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, assignmentWithIntegralValues,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  have h1 : I.ext.pred ⟨"osr1", "piecewiseLinear"⟩
      [⟨fun v => I.ext.fn "u" [v], fun v => I.ext.fnDefined "u" [v]⟩] [] := by tauto
  have h2 : I.ext.pred ⟨"osr1", "piecewiseLinear"⟩
      [⟨fun v => I.ext.fn "v" [v], fun v => I.ext.fnDefined "v" [v]⟩] [] := by tauto
  have hm : env "m" + 1 ≠ 0 := by
    have : ¬env "m" = -1 := by tauto
    exact fun h => this (by linear_combination h)
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd h1
  obtain ⟨b, -, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd h2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hp : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "u" [y]) (env "m") ∧ P.powDefined (I.ext.fn "v" [y]) (env "n") :=
    hF.mono fun y hy => by tauto
  have hs : ∀ {y p : 𝕜}, P.powDefined y p → P.powDefined y (p + 1) ∧ P.powDefined y (p + -1) ∧
      P.pow y (p + 1) = P.pow y p * y ∧ P.pow y (p + -1) = P.pow y p * y⁻¹ := fun {y p} h => by
    have h0 := L.pow.ne_zero _ _ h
    have i1 := L.pow.shift_defined _ _ 1 h
    have i2 := L.pow.shift_defined _ _ (-1) h
    have i3 := L.pow.pow_add_int y p 1 h0
    have i4 := L.pow.pow_add_int y p (-1) h0
    push_cast at i1 i2 i3 i4
    exact ⟨i1, i2, by simpa using i3, by simpa using i4⟩
  obtain ⟨p1, p2⟩ := hp.self_of_nhds
  obtain ⟨d1, -⟩ := hu.self_of_nhds
  obtain ⟨d2, -⟩ := hv.self_of_nhds
  have hk : (a * (env "m" + 1)) ≠ 0 := mul_ne_zero ha hm
  have u0 := L.pow.ne_zero _ _ p1
  have v0 := L.pow.ne_zero _ _ p2
  refine ⟨fun y => P.pow (I.ext.fn "u" [y]) (env "m" + 1) * P.pow (I.ext.fn "v" [y]) (env "n") * (a * (env "m" + 1))⁻¹, _, -1 * (b * env "n" * (a * (env "m" + 1))⁻¹),
    ((L.hasDerivAt_pow_comp d1 (.inr (hs p1).1)).mul (L.hasDerivAt_pow_comp d2 (.inr p2))).mul_const _, ?_, ?_⟩
  · have e1 : env "m" + 1 + -1 = env "m" := by ring
    have e2 : env "n" + -1 * 1 = env "n" + -1 := by ring
    rw [e1, e2, (hs p1).2.2.1, (hs p2).2.2.2]
    generalize P.pow (I.ext.fn "u" [t]) (env "m") = X, P.pow (I.ext.fn "v" [t]) (env "n") = Y,
      I.ext.fn "u" [t] = u, I.ext.fn "v" [t] = v at *
    field_simp
    ring
  · filter_upwards [hu, hv, hp] with y hy hz hw
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    have i1 := (hs hw.1).1
    have i2 := (hs hw.2).2.1
    rw [e3]
    refine ⟨by tauto, fun Φ => ?_⟩
    rw [e1, e2]
    exact ⟨by tauto, by ring⟩

theorem rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor.heads rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor.heads]) _ rfl)⟩

theorem rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor.heads rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule012TwoFunctionPowersReductionWithPartsDivisor.heads]) _ rfl)⟩

def rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor : CalculusRule := { rubi09_02Rule013TwoFunctionPowersReduction with
    id := "integration.rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor"
    conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
      .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
      .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)] }

noncomputable def rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.piecewiseLinear]

theorem rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor.conditions rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor.body rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor.result rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor.integrals := by
  refine L.reductionHolds_of_hasDerivAt_one_integral fun env hc t hF => ?_
  simp only [rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor, rubi09_02Rule013TwoFunctionPowersReduction, conditionHoldsWithPowers_pred, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, assignmentWithIntegralValues,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  have h1 : I.ext.pred ⟨"osr1", "piecewiseLinear"⟩
      [⟨fun v => I.ext.fn "u" [v], fun v => I.ext.fnDefined "u" [v]⟩] [] := by tauto
  have h2 : I.ext.pred ⟨"osr1", "piecewiseLinear"⟩
      [⟨fun v => I.ext.fn "v" [v], fun v => I.ext.fnDefined "v" [v]⟩] [] := by tauto
  have hm : env "m" + env "n" + 1 ≠ 0 := by
    have : ¬env "m" + env "n" + 1 = 0 := by tauto
    exact fun h => this (by linear_combination h)
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd h1
  obtain ⟨b, -, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd h2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hp : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "u" [y]) (env "m") ∧ P.powDefined (I.ext.fn "v" [y]) (env "n") :=
    hF.mono fun y hy => by tauto
  have hs : ∀ {y p : 𝕜}, P.powDefined y p → P.powDefined y (p + 1) ∧ P.powDefined y (p + -1) ∧
      P.pow y (p + 1) = P.pow y p * y ∧ P.pow y (p + -1) = P.pow y p * y⁻¹ := fun {y p} h => by
    have h0 := L.pow.ne_zero _ _ h
    have i1 := L.pow.shift_defined _ _ 1 h
    have i2 := L.pow.shift_defined _ _ (-1) h
    have i3 := L.pow.pow_add_int y p 1 h0
    have i4 := L.pow.pow_add_int y p (-1) h0
    push_cast at i1 i2 i3 i4
    exact ⟨i1, i2, by simpa using i3, by simpa using i4⟩
  obtain ⟨p1, p2⟩ := hp.self_of_nhds
  obtain ⟨d1, -⟩ := hu.self_of_nhds
  obtain ⟨d2, -⟩ := hv.self_of_nhds
  have hk : (a * (env "m" + env "n" + 1)) ≠ 0 := mul_ne_zero ha hm
  have u0 := L.pow.ne_zero _ _ p1
  have v0 := L.pow.ne_zero _ _ p2
  refine ⟨fun y => P.pow (I.ext.fn "u" [y]) (env "m" + 1) * P.pow (I.ext.fn "v" [y]) (env "n") * (a * (env "m" + env "n" + 1))⁻¹, _, -1 * (env "n" * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]) * (a * (env "m" + env "n" + 1))⁻¹),
    ((L.hasDerivAt_pow_comp d1 (.inr (hs p1).1)).mul (L.hasDerivAt_pow_comp d2 (.inr p2))).mul_const _, ?_, ?_⟩
  · have e1 : env "m" + 1 + -1 = env "m" := by ring
    have e2 : env "n" + -1 * 1 = env "n" + -1 := by ring
    rw [e1, e2, (hs p1).2.2.1, (hs p2).2.2.2]
    generalize P.pow (I.ext.fn "u" [t]) (env "m") = X, P.pow (I.ext.fn "v" [t]) (env "n") = Y,
      I.ext.fn "u" [t] = u, I.ext.fn "v" [t] = v at *
    field_simp
    ring
  · filter_upwards [hu, hv, hp, PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)] with y hy hz hw hK
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    have i1 := (hs hw.1).1
    have i2 := (hs hw.2).2.1
    rw [e3]
    refine ⟨by tauto, fun Φ => ?_⟩
    rw [e1, e2, hK]
    exact ⟨by tauto, by ring⟩

theorem rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor.heads rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor.heads]) _ rfl)⟩

theorem rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor.heads rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule013TwoFunctionPowersReductionWithPartsDivisor.heads]) _ rfl)⟩

end

end OSR.Rubi
