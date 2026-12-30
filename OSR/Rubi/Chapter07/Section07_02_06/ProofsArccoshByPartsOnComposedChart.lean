module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Comparison
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules024To026AndUnreleasedRule026
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSecantFunctions
import OSR.Toolkit.SharedTwoIntegrals

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace ComposedArccoshByParts

abbrev acU : Expr := .app1 .arccosh (.fn "u" (.args [.var "x"]))
abbrev vX : Expr := .fn "v" (.args [.var "x"])
abbrev acGuard : Expr := .app2 .add acU (.app2 .mul (.int 0) vX)
abbrev dArccosh : Expr := .bind ⟨"calculus1", "diff"⟩ "x" (.args [acU]) (.args [.var "x"])
abbrev acDifferentiable : Condition := .pred ⟨"osr1", "differentiable"⟩ "x" (.args [acGuard]) .nil
abbrev arccoshResiduals : List (String × Expr) := [("I1", vX), ("I2", .app2 .mul (.var "I1") dArccosh)]

end ComposedArccoshByParts

open ComposedArccoshByParts

/-- Differentiate `arccosh(u(x))` as a whole in the residual, even at a stationary endpoint. -/
def rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative : CalculusRule :=
  { rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts with
    id := rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.id ++ "WithComposedDerivative"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m:24"
    conditions := rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.conditions ++ [acDifferentiable]
    integrals := arccoshResiduals }

noncomputable def rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads : List HeadSemantics := [Heads.derivative, Heads.differentiable]

/-- Differentiate `arccosh(u(x))` as a whole in the residual, even at a stationary endpoint. -/
def rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative : CalculusRule :=
  { rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts with
    id := rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.id ++ "WithComposedDerivative"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:26"
    conditions := rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.conditions ++ [acDifferentiable]
    integrals := arccoshResiduals }

noncomputable def rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads : List HeadSemantics := [Heads.derivative, Heads.differentiable]

private theorem composed_arccosh_by_parts {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {G : Expr}
    (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I)
    (hG : G = rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts.result ∨ G = rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts.result) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.conditions rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.body G arccoshResiduals := by
  refine L.shared_integral_reduction_holds_of_linear_result fun env hc t hF => ?_
  replace hc := L.conditionHoldsWithPowers_of_allConditionsHold hc
  have hd := hc acDifferentiable (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative, rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts])
  have hF' := hF.mono fun _ h => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h
  simp only [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative, rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts, acDifferentiable, acGuard, acU, vX,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    Expr.args, Function.update_self, Int.cast_zero, zero_mul, add_zero, and_true, true_and] at hd hF'
  have hu := hF'.mono fun _ h => h.2
  simp only [evalBodiesAsFunctionsWithPowers, evalBodies, Expr.args] at hd
  have hn : DifferentiableAt 𝕜 (fun v => I.fn .arccosh (I.ext.fn "u" [v])) t := by
    apply (DifferentiableAt.congr_of_eventuallyEq ((dd _).mp hd.2 t ?_) (.of_forall fun v => ?_))
    · simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers]
        using hF'.mono (fun _ h => And.intro h.2 h.1)
    · simp [evalWithPowers, evalArgumentsWithPowers, Expr.args]
  have hv := hn.hasDerivAt
  have hb := hF'.self_of_nhds
  rcases hG with rfl | rfl <;>
    refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (I.ext.fn "u" [v]), fun _ => -env "b", _, ?_,
      (hv.const_mul (env "b")).const_add (env "a"), hasDerivAt_const _ _, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative, rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByParts, rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByParts, acU, vX, dArccosh, exprValue, TermIsDefined, Expr.args, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, eval, evalArguments,
      Defined, DefinedArguments, Function.update, rd.dom, rd.val, DefinedSomewhere, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, hu, hb, hn] <;> try (intros; ring)
  all_goals exact ⟨t, hb.2⟩

theorem rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative_holds_real :
    rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.HoldsForAllExponentsWithHeads
      rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads, Heads.derivative, Heads.differentiable], fun E hE => ?_⟩
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads]) hE
  have dd := differentiableHeadHasItsMeaning_real (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads]) hE
  exact composed_arccosh_by_parts (.realWithHeads E) rd dd (.inl rfl)

theorem rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative_holds_complex :
    rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.HoldsForAllExponentsWithHeads
      rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads, Heads.derivative, Heads.differentiable], fun E hE => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads]) hE
  have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi07_02_06Rule024FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads]) hE
  exact composed_arccosh_by_parts (.complexWithHeads E) rd dd (.inl rfl)

theorem rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative_holds_real :
    rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.HoldsForAllExponentsWithHeads
      rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads, Heads.derivative, Heads.differentiable], fun E hE => ?_⟩
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads]) hE
  have dd := differentiableHeadHasItsMeaning_real (by simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads]) hE
  exact composed_arccosh_by_parts (.realWithHeads E) rd dd (.inr rfl)

theorem rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative_holds_complex :
    rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.HoldsForAllExponentsWithHeads
      rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads, Heads.derivative, Heads.differentiable], fun E hE => ?_⟩
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads]) hE
  have dd := differentiableHeadHasItsMeaning_complex (by simp [rubi07_02_06UnreleasedRule026FunctionTimesLinearInArccoshOfFunctionByPartsWithComposedDerivative.heads]) hE
  exact composed_arccosh_by_parts (.complexWithHeads E) rd dd (.inr rfl)

end OSR.Rubi
