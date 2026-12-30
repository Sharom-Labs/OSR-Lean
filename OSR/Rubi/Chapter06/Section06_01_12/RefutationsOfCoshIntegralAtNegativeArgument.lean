module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules019To020
import OSR.FractionalPower.WithExt
import OSR.Toolkit.IntegerLiterals

@[expose] public noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def coshIntegralNegativeArgument : HeadInterpretation ℝ :=
  HeadInterpretation.ofList [(Heads.coshIntegral.sym, Heads.coshIntegral.real.get (by rfl))]

/-- At `d = -1`, `n = x = 1`, the source is defined while the written real
`CoshIntegral` would have to take the negative argument `-1`. -/
theorem rubi06_01_12Rule020CoshOfXPowerOverXClosedForm_not_holds_real :
    ¬ rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.HoldsForAllExponentsWithHeads rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads .real := by
  let r := rubi06_01_12Rule020CoshOfXPowerOverXClosedForm
  let E := coshIntegralNegativeArgument
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let env : String → ℝ := fun s => if s = "d" then -1 else 1
  have hAdm : E.Admits HeadSemantics.real rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads := by
    simp [rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads, E, coshIntegralNegativeArgument,
      Heads.coshIntegral, HeadInterpretation.Admits, HeadInterpretation.GivesMeaning,
      HeadInterpretation.ofList, lookupMeaning]
  intro h
  have hOld : AntiderivativeHoldsForAllExponents I P "x" r.conditions r.body r.result := h.2 E hAdm
  apply not_antiderivativeHoldsForAllExponents_of_result_not_defined env (1 : ℝ) ?_ ?_ ?_ hOld
  · intro c hc
    simp [r, rubi06_01_12Rule020CoshOfXPowerOverXClosedForm] at hc
    rcases hc with rfl | rfl <;>
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, I, env]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    change 0 < x at hx
    norm_num [r, rubi06_01_12Rule020CoshOfXPowerOverXClosedForm, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, I, P, env, hx, hx.ne', Function.update]
  · norm_num [r, rubi06_01_12Rule020CoshOfXPowerOverXClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, Expr.args, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, I, P, E, env,
      coshIntegralNegativeArgument, Heads.coshIntegral, HeadInterpretation.ofList, lookupMeaning, Function.update]

end OSR.Rubi
