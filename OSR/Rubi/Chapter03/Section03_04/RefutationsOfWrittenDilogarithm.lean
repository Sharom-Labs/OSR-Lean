module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules001To038AndUnreleasedRule039
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public noncomputable section

/-! A complex logarithm can have a written value where the corresponding dilogarithm does not. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private abbrev dilogarithmOriginal := rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm

private def dilogarithmCutWitness : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"rubi1", "PolyQ"⟩, Heads.isPolynomialMeaning),
      (⟨"rubi1", "PolyLog"⟩, Heads.polyLog.complex.get (by rfl)),
      (⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
      (⟨"osr1", "agree"⟩, Heads.agreeMeaning)] with
    fn := fun name args => if name = "p" then 1 - args.headD 0
      else if name = "Pq" then args.headD 0 else if name = "k" then -1 else 1
    fnDefined := fun _ _ => True }

set_option maxHeartbeats 400000 in
/-- Take `p = 1 - x`, `q = 1`, `Pq = x`, and `m = k = -1`. The printed
agreement holds, but the written result calls the dilogarithm at `2` when `x = 2`. -/
theorem rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm_not_holds_complex :
    ¬ rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.HoldsForAllExponentsWithHeads rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads .complex := by
  let E := dilogarithmCutWitness
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have hAdm : E.Admits HeadSemantics.complex rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads := by
    simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads,
      E, dilogarithmCutWitness, HeadInterpretation.Admits, HeadInterpretation.GivesMeaning,
      HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomial, Heads.polyLog, Heads.derivative, Heads.agree, Heads.isPolynomialMeaning, Heads.derivativeMeaning, Heads.agreeMeaning]
  intro h
  have hOld : AntiderivativeHoldsForAllExponents I P "x" dilogarithmOriginal.conditions dilogarithmOriginal.body dilogarithmOriginal.result :=
    (holdsOffBranchCutsWithPowers_iff.1 ((holdsOffAllCutsWithHeads_of_holdsForAllExponentsWithHeads (by decide) h).2 E hAdm)).2.2
  apply not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun _ => -1) (2 : ℂ) ?_ ?_ ?_ hOld
  · intro c hc
    simp [dilogarithmOriginal, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [I, P, E, dilogarithmCutWitness,
      ConditionHoldsWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers,
      DefinedArgumentsWithPowers, Expr.args, DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers,
      evalBodiesAsFunctions, evalBodies, HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomialMeaning,
      Heads.IsPolynomialFunction, Heads.agreeMeaning, Heads.derivativeMeaning,
      DefinedSomewhere, Defined, DefinedArguments, eval, evalArguments, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.cpow_neg_one, Complex.cpow_one,
      intValue?_eq_some_iff, Function.update]
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨1 - Polynomial.X, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨⟨⟨1, Or.inr ⟨one_ne_zero, -1, by simp⟩⟩, ⟨1, by fun_prop⟩⟩, ?_⟩
      intro v hv _
      exact inv_mul_cancel₀ (hv.elim Complex.slitPlane_ne_zero And.left)
  · filter_upwards [eventually_ne_nhds (show (2 : ℂ) ≠ 0 by norm_num),
      eventually_ne_nhds (show (2 : ℂ) ≠ 1 by norm_num)] with v h0 h1
    norm_num [dilogarithmOriginal, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm,
      I, P, E, dilogarithmCutWitness, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      Complex.cpow_neg_one, Complex.cpow_one, Function.update, h0, sub_ne_zero.mpr h1.symm]
    exact Or.inr ⟨-1, by simp⟩
  · norm_num [dilogarithmOriginal, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm,
      I, P, E, dilogarithmCutWitness, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      Complex.cpow_neg_one, Complex.cpow_one, Function.update, HeadInterpretation.ofList, lookupMeaning, Heads.polyLog,
      Heads.polyLogPlane]

end OSR.Rubi
