module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules033To036
public import OSR.Toolkit.ComposedReductionSlopes
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.ComposedReductionSlopes

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi07_05_02Rule033ArcsechOfFunctionReduction with
    id := "integration.rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:31"
    conditions := [zeroOnSource (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
      (slopeError (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.var "x") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1))))),
      zeroOnSource (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (diffX (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.int (-1)))))] }

noncomputable def rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart_holds_complex :
    rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) (by decide) (by decide) (by decide)

theorem rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart_holds_real :
    rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) (by decide) (by decide) (by decide)

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi07_05_02Rule034ArccschOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi07_05_02Rule034ArccschOfFunctionReduction with
    id := "integration.rubi07_05_02Rule034ArccschOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:32"
    conditions := [zeroOnSource (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
      (slopeError (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.var "x") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1))))),
      zeroOnSource (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (diffX (.app2 .mul (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2)) (.int (-1)))))] }

noncomputable def rubi07_05_02Rule034ArccschOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi07_05_02Rule034ArccschOfFunctionReductionOnComposedChart_holds_complex :
    rubi07_05_02Rule034ArccschOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi07_05_02Rule034ArccschOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule034ArccschOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule034ArccschOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi07_05_02Rule034ArccschOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) (by decide) (by decide) (by decide)

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReduction with
    id := "integration.rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:33"
    conditions := [zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
      (weightedSlope (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))
        (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.fn "u" (.args [(.var "x")]))) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1))))),
      zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (diffX (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.fn "u" (.args [(.var "x")]))) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.int (-1))))),
      .ne up (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart_holds_complex :
    rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_weighted_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart])
    (by decide) (by decide) (by decide) (by decide)

theorem rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart_holds_real :
    rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_weighted_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [rubi07_05_02Rule035LinearPowerTimesLinearInArcsechOfFunctionReductionOnComposedChart])
    (by decide) (by decide) (by decide) (by decide)

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReduction with
    id := "integration.rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:34"
    conditions := [zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
      (weightedSlope (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1))))),
      zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (diffX (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2))) (.int (-1))))),
      .ne up (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionOnComposedChart_holds_complex :
    rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_weighted_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [rubi07_05_02Rule036LinearPowerTimesLinearInArccschOfFunctionReductionOnComposedChart])
    (by decide) (by decide) (by decide) (by decide)

private noncomputable def constantExampleHeads : HeadInterpretation ℝ :=
  { HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
      (Heads.rewritesSymbol, Heads.rewritesMeaning)] with
    fn := fun _ _ => (1 / 2), fnDefined := fun _ _ => True }

/-- The printed reduction admits the stationary input `u(x) = 1/2`. -/
example :
    let I := FieldInterpretation.real.withHeadInterpretation constantExampleHeads
    let P := PowerExtension.realWithHeads constantExampleHeads
    let r := rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c) ∧
      DefinedWithPowers I P (fun _ => 1) r.body := by
  have i₁ : intValue? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)
  have i₂ : intValue? (2 : ℝ) = some 2 := (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)
  have h₁ : (1 / 2 : ℝ) ^ (-1 : ℝ) = 2 := by rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have h₂ : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  simp [rubi07_05_02Rule033ArcsechOfFunctionReductionOnComposedChart, zeroOnSource, slopeError, diffX,
    rubi07_05_02Rule033ArcsechOfFunctionReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    evalBodiesAsFunctionsWithPowers, Expr.args, DefinedArguments, evalArguments, DefinedSomewhere,
    Defined, eval, evalBodies, evalBodiesAsFunctions, Heads.rewritesSymbol, Heads.rewritesMeaning,
    Heads.derivativeMeaning, constantExampleHeads, HeadInterpretation.ofList, lookupMeaning,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, i₁, i₂, h₁, h₂]
  norm_num

end OSR.Rubi
