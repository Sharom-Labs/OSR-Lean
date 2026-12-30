module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_08.StatedRules027To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmCutValues

@[expose] public noncomputable section

/-! The written polylogarithm factor need not cancel a principal-logarithm jump. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private def movingLogInterpretation : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
      (⟨"osr1", "differentiable"⟩, Heads.differentiable.complex.get (by rfl)),
      (Heads.polyLog.sym, Heads.polyLog.complex.get (by rfl))] with
    fn := fun name args => if name = "w" then args.headD 0 else 1 / 2
    fnDefined := fun _ _ => True }

local macro "moving_log_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, movingLogInterpretation, HeadInterpretation.ofList, lookupMeaning,
    Heads.polyLog, Heads.derivative, Heads.derivativeMeaning, Heads.differentiable, Heads.isDifferentiableWhereDefinedMeaning,
    HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args,
    DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies,
    DefinedSomewhere, Defined, DefinedArguments, eval, evalArguments, assignmentWithIntegralValues,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.cpow_neg_one, Complex.cpow_one, intValue?_eq_some_iff] $[$l]?)

/-- For `q = 1`, `n = -1`, constant `v = 1/2` and `w(x) = x`, the written
product equals `log x`. The residual admits the slope `-1` at `x = -1`, but
subtracting the corresponding affine primitive cannot make the result continuous. -/
theorem rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction_not_holds_complex :
    ¬ rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.HoldsForAllExponentsWithHeads rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.heads .complex := by
  let r := rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction
  let E := movingLogInterpretation
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let env : String → ℂ := fun name => if name = "n" then -1 else 1
  have hAdm : E.Admits HeadSemantics.complex rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.heads := by
    moving_log_simp [rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.heads, E]
  have hd : (1 / 2 : ℂ) ∈ Heads.polyLogPlane := by norm_num [Heads.polyLogPlane, Complex.div_re]
  have hp : Heads.complexPolyLog 0 (1 / 2 : ℂ) = 1 := by
    rw [Heads.complexPolyLog_zero_left hd]
    norm_num
  intro h
  have hOld : ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals :=
    (holdsOffBranchCutsWithPowers_iff.1 ((holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) h).2 E hAdm)).2.2
  have hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c := by
    intro c hc
    simp [r, rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction] at hc
    rcases hc with rfl | rfl <;> moving_log_simp [I, P, E, env]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update env "x" v) r.body := by
    filter_upwards [eventually_ne_nhds (show (-1 : ℂ) ≠ 0 by norm_num)] with v hv
    moving_log_simp [r, rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction, I, P, E, env, hd, hv]
  have H := (hOld _ hc _ hF).2 (fun _ x => -x) (by
    rintro i hi
    simp [r, rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction] at hi
    subst i
    moving_log_simp [I, P, E, env, hp]
    exact (hasDerivAt_id _).neg)
  apply CalculusAudit.not_continuousAt_log_of_neg_real (z := -1) (by norm_num) (by norm_num)
  have Hc := H.2.continuousAt
  moving_log_simp [r, rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction, I, P, E, env, hp] at Hc
  exact (Hc.sub (continuousAt_id : ContinuousAt (fun x : ℂ => x) (-1))).congr (.of_forall fun x => add_sub_cancel_right _ _)

end OSR.Rubi
