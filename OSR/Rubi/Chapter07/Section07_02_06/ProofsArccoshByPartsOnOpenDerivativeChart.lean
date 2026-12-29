module

public import OSR.Rubi.Chapter07.Section07_02_06.ArccoshDerivativeChart
public import OSR.Rubi.Chapter07.Section07_02_06.ProofsRule024AndUnreleasedRule026OfLinearInArccoshOfFunctionByPartsPart2
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SharedTwoIntegrals

@[expose] public section
noncomputable section

/-! # Real arccosh reductions with differentiability restricted to the open chart -/

namespace OSR.Rubi
open OSR.FractionalPower OSR.Calculus OSR.Toolkit Filter Topology

local notation "I" => FieldInterpretation.real.withHeadInterpretation
local notation "P" => PowerExtension.realWithHeads

set_option quotPrecheck false
local notation "chartGuard" => Expr.app2 .mul (.fn "v" (.args [.var "x"])) (.app1 .arccosh innerU)

/-- Use the written derivative chart without requiring differentiability at its endpoint. -/
def rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart : CalculusRule := { rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction with
  id := rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.id ++ "OnOpenDerivativeChart"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m:24"
  conditions := rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.conditions ++ arccoshChartConditions chartGuard rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.body }

noncomputable def rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.heads : List HeadSemantics :=
  [Heads.derivative, Heads.differentiable, Heads.nonconstant, Heads.openDomain]

private theorem rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart_holds_of_laws {E : HeadInterpretation ℝ} (L : InterpretationLaws (I E) (P E)) (hc' : ArccoshDerivativeLaws (I E))
    (rd : DerivativeHeadHasItsMeaning (I E)) (dd : DifferentiableHeadHasItsMeaning (I E))
    :
    SharedIntegralReductionHoldsForAllExponents (I E) (P E) "x" rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.conditions (undefinedOnBranchCutsOf rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.body [innerUMinusOne]) rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.result rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.integrals := by
  refine L.shared_integral_reduction_holds_of_linear_result fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have originalNear := hF
  have hD (ρ : String → ℝ) := @defined_and_u_ne_one_away_from_arccosh_cut_real E ρ rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.body
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => innerU_defined_of_arccosh_innerU_defined ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  have hg := hF.mono fun v hv =>
    (show DefinedWithPowers (I E) (P E) (Function.update env "x" v) chartGuard from by
      have dh := rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_factors_defined_of_integrand_defined env v hv
      simpa [Defined, DefinedArguments, eval, evalArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers] using dh)
  have hp : ∀ᶠ v in 𝓝 t, E.fnDefined "u" [v] ∧ 1 < E.fn "u" [v] := originalNear.mono fun v hv => by
    have hv' := (definedWithPowers_undefinedOnBranchCutsOf_real rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.body [innerUMinusOne]).mp
      ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)
    have H := hv'.2 innerUMinusOne (by simp)
    simpa [innerUMinusOne, innerU, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, add_comm (-1 : ℝ), ← sub_eq_add_neg, sub_pos] using H
  have D := arccosh_chart_differentiable dd (fun c h => hc c (List.mem_append_right _ h)) hg hF hp
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, hf⟩ := hu.self_of_nhds
  obtain ⟨r1, r2, r3⟩ := hc'.root _ hf
  have h0 : ¬(I E).root (-1 + (I E).ext.fn "u" [t]) 2 * (I E).root (1 + (I E).ext.fn "u" [t]) 2 = 0 := mul_ne_zero (L.root_ne_zero r1 hS) (L.root_ne_zero r2 r3)
  have hW : HasDerivAt (fun v => (I E).fn .arccosh ((I E).ext.fn "u" [v])) _ t := (hc'.arccosh _ hf hS).comp t m2
  simp only [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart, rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction, rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts] at ht ⊢
  read_rule at ht ⊢
  refine ⟨fun v => env "a" + env "b" * (I E).fn .arccosh ((I E).ext.fn "u" [v]), fun _ => -1 * env "b", _, fun v y z => ?_,
    (hW.const_mul (env "b")).const_add (env "a"), hasDerivAt_const _ _, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · intros
    beta_reduce
    rw [mul_inv]
    ring
  all_goals repeat' first | assumption | apply And.intro | tauto | ring1

theorem rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.heads rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.heads, Heads.derivative, Heads.differentiable,
    Heads.nonconstant, Heads.nonconstantSymbol, Heads.openDomain], fun E hE => ?_⟩
  have dd := differentiableHeadHasItsMeaning_real (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.heads]) hE
  have dn := nonconstantHeadHasItsMeaning_real (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.heads]) hE
  have op := openDomainHeadHasItsMeaning_real (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.heads]) hE
  refine ⟨(arccosh_chart_thin (g := chartGuard) (by decide) dd dn op (fun env v hv => ?_)
    (fun c h => List.mem_append_right _ h)).branchCutsLeaveAPoint,
    rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.heads]) hE) dd⟩
  have h := rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_factors_defined_of_integrand_defined env v hv
  simpa [Defined, DefinedArguments, eval, evalArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers] using h

/-- Use the written derivative chart without requiring differentiability at its endpoint. -/
def rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart : CalculusRule := { rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction with
  id := rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.id ++ "OnOpenDerivativeChart"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:26"
  conditions := rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.conditions ++ arccoshChartConditions chartGuard rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.body }

noncomputable def rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.heads : List HeadSemantics :=
  [Heads.derivative, Heads.differentiable, Heads.nonconstant, Heads.openDomain]

private theorem rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart_holds_of_laws {E : HeadInterpretation ℝ} (L : InterpretationLaws (I E) (P E)) (hc' : ArccoshDerivativeLaws (I E))
    (rd : DerivativeHeadHasItsMeaning (I E)) (dd : DifferentiableHeadHasItsMeaning (I E))
    :
    SharedIntegralReductionHoldsForAllExponents (I E) (P E) "x" rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.conditions (undefinedOnBranchCutsOf rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.body [innerUMinusOne]) rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.result rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.integrals := by
  refine L.shared_integral_reduction_holds_of_linear_result fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have originalNear := hF
  have hD (ρ : String → ℝ) := @defined_and_u_ne_one_away_from_arccosh_cut_real E ρ rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.body
  have hS := (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => innerU_defined_of_arccosh_innerU_defined ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv)
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [Function.update_self] at hS
  have hg := hF.mono fun v hv =>
    (show DefinedWithPowers (I E) (P E) (Function.update env "x" v) chartGuard from by
      have dh := rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_factors_defined_of_integrand_defined env v hv
      simpa [Defined, DefinedArguments, eval, evalArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers] using dh)
  have hp : ∀ᶠ v in 𝓝 t, E.fnDefined "u" [v] ∧ 1 < E.fn "u" [v] := originalNear.mono fun v hv => by
    have hv' := (definedWithPowers_undefinedOnBranchCutsOf_real rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.body [innerUMinusOne]).mp
      ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)
    have H := hv'.2 innerUMinusOne (by simp)
    simpa [innerUMinusOne, innerU, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, add_comm (-1 : ℝ), ← sub_eq_add_neg, sub_pos] using H
  have D := arccosh_chart_differentiable dd (fun c h => hc c (List.mem_append_right _ h)) hg hF hp
  obtain ⟨m1, m2⟩ := rd.derivative_head_defined_and_eq_at (hu.mono fun _ h => h.1) D
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, hf⟩ := hu.self_of_nhds
  obtain ⟨r1, r2, r3⟩ := hc'.root _ hf
  have h0 : ¬(I E).root (-1 + (I E).ext.fn "u" [t]) 2 * (I E).root (1 + (I E).ext.fn "u" [t]) 2 = 0 := mul_ne_zero (L.root_ne_zero r1 hS) (L.root_ne_zero r2 r3)
  have hW : HasDerivAt (fun v => (I E).fn .arccosh ((I E).ext.fn "u" [v])) _ t := (hc'.arccosh _ hf hS).comp t m2
  simp only [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart, rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction, rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts] at ht ⊢
  read_rule at ht ⊢
  refine ⟨fun v => env "a" + env "b" * (I E).fn .arccosh ((I E).ext.fn "u" [v]), fun _ => -1 * env "b", _, fun v y z => ?_,
    (hW.const_mul (env "b")).const_add (env "a"), hasDerivAt_const _ _, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · intros
    beta_reduce
    rw [mul_inv]
    ring
  all_goals repeat' first | assumption | apply And.intro | tauto | ring1

theorem rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.heads rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.heads, Heads.derivative, Heads.differentiable,
    Heads.nonconstant, Heads.nonconstantSymbol, Heads.openDomain], fun E hE => ?_⟩
  have dd := differentiableHeadHasItsMeaning_real (by simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.heads]) hE
  have dn := nonconstantHeadHasItsMeaning_real (by simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.heads]) hE
  have op := openDomainHeadHasItsMeaning_real (by simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.heads]) hE
  refine ⟨(arccosh_chart_thin (g := chartGuard) (by decide) dd dn op (fun env v hv => ?_)
    (fun c h => List.mem_append_right _ h)).branchCutsLeaveAPoint,
    rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsOnOpenDerivativeChart.heads]) hE) dd⟩
  have h := rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsNonconstantFunction_factors_defined_of_integrand_defined env v hv
  simpa [Defined, DefinedArguments, eval, evalArguments, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers] using h

end OSR.Rubi
