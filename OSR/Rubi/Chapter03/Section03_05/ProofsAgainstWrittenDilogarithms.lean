module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public noncomputable section

/-! A stationary argument of the logarithm can still put the written dilogarithm on its cut. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private def stationaryDilogarithmCut : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"rubi1", "PolyLog"⟩, Heads.polyLog.complex.get (by rfl)),
      (⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
      (⟨"osr1", "differentiable"⟩, Heads.differentiable.complex.get (by rfl))] with
    fn := fun name _ => if name = "v" then -1 else 1
    fnDefined := fun _ _ => True }

local macro "dilog_cut_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, stationaryDilogarithmCut, HeadInterpretation.ofList, lookupMeaning,
    Heads.polyLog, Heads.derivative, Heads.derivativeMeaning, Heads.differentiable, Heads.isDifferentiableWhereDefinedMeaning, Heads.polyLogPlane,
    HeadInterpretation.Admits, HeadInterpretation.GivesMeaning,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, Expr.args, DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers,
    evalBodiesAsFunctions, evalBodies, DefinedSomewhere, Defined, DefinedArguments, eval, evalArguments,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.cpow_neg_one, Complex.cpow_one, intValue?_eq_some_iff] $[$l]?)

/-- For `q = 1` and constant `v = -1`, the source vanishes but the result calls `Li₂(2)`. -/
theorem rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm_not_holds_complex :
    ¬ rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.HoldsForAllExponentsWithHeads rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.heads .complex := by
  let r := rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm
  let E := stationaryDilogarithmCut
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have hAdm : E.Admits HeadSemantics.complex rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.heads := by
    dilog_cut_simp [rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.heads, E]
  intro h
  have hOld : AntiderivativeHoldsForAllExponents I P "x" r.conditions r.body r.result :=
    (holdsOffBranchCutsWithPowers_iff.1 ((holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) h).2 E hAdm)).2.2
  apply not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun _ => 1) (1 : ℂ) ?_ ?_ ?_ hOld
  · intro c hc
    simp [r, rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm] at hc
    subst c
    dilog_cut_simp [I, P, E]
  · filter_upwards with v
    dilog_cut_simp [r, rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm, I, P, E]
  · dilog_cut_simp [r, rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm, I, P, E]

/-- For `a = b = q = u = 1` and constant `v = -1`, the residual calls `Li₂(2)`. -/
theorem rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction_not_holds_complex :
    ¬ rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.HoldsForAllExponentsWithHeads rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.heads .complex := by
  let r := rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction
  let E := stationaryDilogarithmCut
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have hAdm : E.Admits HeadSemantics.complex rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.heads := by
    dilog_cut_simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.heads, E]
  intro h
  have hOld : ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals :=
    (holdsOffBranchCutsWithPowers_iff.1 ((holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) h).2 E hAdm)).2.2
  have hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c := by
    intro c hc
    simp [r, rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction] at hc
    rcases hc with rfl | rfl | rfl <;> dilog_cut_simp [I, P, E]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers I P (Function.update (fun _ => 1) "x" v) r.body := by
    filter_upwards with v
    dilog_cut_simp [r, rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction, I, P, E]
  have hResidual := (hOld _ hc _ hF).1 _ List.mem_cons_self |>.self_of_nhds
  dilog_cut_simp [r, rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction, I, P, E] at hResidual

end OSR.Rubi
