module

public import OSR.Rubi.Chapter07.Section07_02_06.ArccoshDerivativeChart
public import OSR.Rubi.Chapter07.Section07_02_06.ProofsRules022To023ByReductionPart2
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Real arccosh reductions with differentiability restricted to the open chart -/

namespace OSR.Rubi
open OSR.FractionalPower OSR.Calculus OSR.Toolkit Filter Topology

local notation "I" => FieldInterpretation.real.withHeadInterpretation
local notation "P" => PowerExtension.realWithHeads

set_option quotPrecheck false
local notation "chartGuard" => Expr.app1 .arccosh innerU

/-- Use the written derivative chart without requiring differentiability at its endpoint. -/
def rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart : CalculusRule := { rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction with
  id := rubi07_02_06Rule022ArccoshOfFunctionReduction.id ++ "OnOpenDerivativeChart"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:22"
  conditions := rubi07_02_06Rule022ArccoshOfFunctionReduction.conditions ++ arccoshChartConditions chartGuard rubi07_02_06Rule022ArccoshOfFunctionReduction.body }

noncomputable def rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart.heads : List HeadSemantics :=
  [Heads.derivative, Heads.differentiable, Heads.nonconstant, Heads.openDomain]

private theorem rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart_holds_real_with_heads_aux {E : HeadInterpretation ℝ} (L : InterpretationLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E))
    (cc : ArccoshDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E))
    (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart.conditions
      (undefinedOnBranchCutsOf rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart.body [(.app2 .add (.int (-1)) (.fn "u" (.args [.var "x"])))])
        rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart.result rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart.integrals := by
  refine L.reduction_near_cut (derivative% rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart) rfl
      (by decide) fun env hc x hF hN hC => ?_
  replace hC := hC.mono fun v h => h _ List.mem_cons_self
  have h1 : -1 + E.fn "u" [x] ≠ 0 := by
    have := hC.self_of_nhds
    simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation] using this.2.ne'
  have conditions := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hSource := hN.mono fun _ h => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h
  have hg := hSource.mono fun _ h =>
    (definedWithPowers_of_containsSubterm rubi07_02_06Rule022ArccoshOfFunctionReduction.body (by decide : containsSubterm chartGuard rubi07_02_06Rule022ArccoshOfFunctionReduction.body = true)).1
      h
  have hd := arccosh_chart_differentiable dd (fun c h => conditions c (List.mem_append_right _ h)) hg hSource
    (hC.mono fun v h => by
      simp [innerUMinusOne, innerU, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
        add_comm (-1 : ℝ), ← sub_eq_add_neg, sub_pos] at h
      exact h)
  simp only [rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart, rubi07_02_06Rule022ArccoshOfFunctionReductionNonconstantFunction, rubi07_02_06Rule022ArccoshOfFunctionReduction, predicateConditionsOnFunctions, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  obtain ⟨hu, hf⟩ := hF
  have hu' := hN.mono fun _ h => h.1
  obtain ⟨k1, k3⟩ := rd.derivative_head_defined_and_eq_at hu' hd
  have k2 := And.intro k3 hu'
  obtain ⟨hr1, hr2, hr3⟩ := cc.root _ hf
  have h0 := mul_ne_zero (L.root_ne_zero hr1 h1) (L.root_ne_zero hr2 hr3)
  refine ⟨⟨k1, ⟨⟨⟨hu, hr1⟩, hu, hr2⟩, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FunctionHasDerivativeAt.arccosh cc hf h1 rfl⟩, ?_⟩
  ring

theorem rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart.heads rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart.heads, Heads.derivative, Heads.differentiable,
    Heads.nonconstant, Heads.nonconstantSymbol, Heads.openDomain], fun E hE => ?_⟩
  have dd := differentiableHeadHasItsMeaning_real (by simp [rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart.heads]) hE
  have dn := nonconstantHeadHasItsMeaning_real (by simp [rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart.heads]) hE
  have op := openDomainHeadHasItsMeaning_real (by simp [rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart.heads]) hE
  refine ⟨(arccosh_chart_thin (g := chartGuard) (by decide) dd dn op (fun env v hv => ?_)
    (fun c h => List.mem_append_right _ h)).branchCutsLeaveAPoint,
    rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart_holds_real_with_heads_aux (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_02_06Rule022ArccoshOfFunctionReductionOnOpenDerivativeChart.heads]) hE) dd⟩
  exact (definedWithPowers_of_containsSubterm rubi07_02_06Rule022ArccoshOfFunctionReduction.body (by decide : containsSubterm chartGuard rubi07_02_06Rule022ArccoshOfFunctionReduction.body = true)).1 hv

/-- Use the written derivative chart without requiring differentiability at its endpoint. -/
def rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart : CalculusRule := { rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction with
  id := rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.id ++ "OnOpenDerivativeChart"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:23"
  conditions := rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.conditions ++ arccoshChartConditions chartGuard rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.body }

noncomputable def rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart.heads : List HeadSemantics :=
  [Heads.derivative, Heads.differentiable, Heads.nonconstant, Heads.openDomain]

private theorem rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart_holds_real_with_heads_aux {E : HeadInterpretation ℝ} (L : InterpretationLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E))
    (cc : ArccoshDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E))
    (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart.conditions
      (undefinedOnBranchCutsOf rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart.body [(.app2 .add (.int (-1)) (.fn "u" (.args [.var "x"])))])
        rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart.result rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart.integrals := by
  refine L.reduction_near_cut (derivative% rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart) rfl
      (by decide) fun env hc x hF hN hC => ?_
  replace hC := hC.mono fun v h => h _ List.mem_cons_self
  have h1 : -1 + E.fn "u" [x] ≠ 0 := by
    have := hC.self_of_nhds
    simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation] using this.2.ne'
  have conditions := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hSource := hN.mono fun _ h => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h
  have hg := hSource.mono fun _ h =>
    (definedWithPowers_of_containsSubterm rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.body (by decide : containsSubterm chartGuard rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.body = true)).1
      h
  have hd := arccosh_chart_differentiable dd (fun c h => conditions c (List.mem_append_right _ h)) hg hSource
    (hC.mono fun v h => by
      simp [innerUMinusOne, innerU, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
        add_comm (-1 : ℝ), ← sub_eq_add_neg, sub_pos] at h
      exact h)
  simp only [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart, rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionNonconstantFunction, rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction, predicateConditionsOnFunctions, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  have H1 := hc.1
  have H2 := hc.2.1
  have hP := hF.1
  have hF' := hF.2
  have hN' := hN.mono fun v h => h.2
  have hf := hF'.2
  have hu := hF'.1
  have hu' := hN'.mono fun _ h => h.1
  obtain ⟨k1, k3⟩ := rd.derivative_head_defined_and_eq_at hu' hd
  have k2 := And.intro k3 hu'
  obtain ⟨hr1, hr2, hr3⟩ := cc.root _ hf
  have h0 := mul_ne_zero (L.root_ne_zero hr1 h1) (L.root_ne_zero hr2 hr3)
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := (PowerExtension.realWithHeads E).pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := (PowerExtension.realWithHeads E).pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨⟨hu, hr1⟩, hu, hr2⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2,
      FunctionHasDerivativeAt.arccosh cc hf h1 rfl⟩, ?_⟩
  linear_combination ((PowerExtension.realWithHeads E).pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" *
      ((FieldInterpretation.real.withHeadInterpretation E).fn .arccosh) ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart.heads rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart.heads, Heads.derivative, Heads.differentiable,
    Heads.nonconstant, Heads.nonconstantSymbol, Heads.openDomain], fun E hE => ?_⟩
  have dd := differentiableHeadHasItsMeaning_real (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart.heads]) hE
  have dn := nonconstantHeadHasItsMeaning_real (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart.heads]) hE
  have op := openDomainHeadHasItsMeaning_real (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart.heads]) hE
  refine ⟨(arccosh_chart_thin (g := chartGuard) (by decide) dd dn op (fun env v hv => ?_)
    (fun c h => List.mem_append_right _ h)).branchCutsLeaveAPoint,
    rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart_holds_real_with_heads_aux (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReductionOnOpenDerivativeChart.heads]) hE) dd⟩
  exact (definedWithPowers_of_containsSubterm rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.body (by decide : containsSubterm chartGuard rubi07_02_06Rule023LinearPowerTimesLinearInArccoshOfFunctionReduction.body = true)).1 hv

end OSR.Rubi
