module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules038To041
public import OSR.Toolkit.ComposedReductionSlopes
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.ComposedReductionSlopes

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_01_06Rule038ArcsinOfFunctionReduction with
    id := "integration.rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:38"
    conditions := [zeroOnSource (.app1 .arcsin (.fn "u" (.args [(.var "x")])))
      (slopeError (.app1 .arcsin (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.var "x") (.app1 .arcsin (.fn "u" (.args [(.var "x")])))) (.int (-1)) (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1))))),
      zeroOnSource (.app1 .arcsin (.fn "u" (.args [(.var "x")]))) (diffX (.int (-1)))] }

noncomputable def rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart_holds_real :
    rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) (by decide) (by decide) (by decide)

theorem rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) (by decide) (by decide) (by decide)

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_01_06Rule039ArccosOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_01_06Rule039ArccosOfFunctionReduction with
    id := "integration.rubi05_01_06Rule039ArccosOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:39"
    conditions := [zeroOnSource (.app1 .arccos (.fn "u" (.args [(.var "x")])))
      (slopeError (.app1 .arccos (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.var "x") (.app1 .arccos (.fn "u" (.args [(.var "x")])))) (.int 1) (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1)))))] }

noncomputable def rubi05_01_06Rule039ArccosOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_01_06Rule039ArccosOfFunctionReductionOnComposedChart_holds_real :
    rubi05_01_06Rule039ArccosOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06Rule039ArccosOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule039ArccosOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slope_add_residual (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule039ArccosOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_01_06Rule039ArccosOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self
    (by decide) (by decide)

theorem rubi05_01_06Rule039ArccosOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_01_06Rule039ArccosOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06Rule039ArccosOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule039ArccosOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slope_add_residual (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule039ArccosOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_01_06Rule039ArccosOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self
    (by decide) (by decide)

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReduction with
    id := "integration.rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:40"
    conditions := [zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args [(.var "x")]))))))
      (weightedSlope (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args [(.var "x")])))))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1))))),
      zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args [(.var "x")])))))) (diffX (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))),
      .ne up (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart_holds_real :
    rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_weighted_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart])
    (by decide) (by decide) (by decide) (by decide)

theorem rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_weighted_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [rubi05_01_06Rule040LinearPowerTimesLinearInArcsinOfFunctionReductionOnComposedChart])
    (by decide) (by decide) (by decide) (by decide)

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReduction with
    id := "integration.rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:41"
    conditions := [zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args [(.var "x")]))))))
      (weightedSlope (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args [(.var "x")])))))
        (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1))))),
      zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args [(.var "x")])))))) (diffX (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))),
      .ne up (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart_holds_real :
    rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_weighted_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart])
    (by decide) (by decide) (by decide) (by decide)

theorem rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_weighted_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [rubi05_01_06Rule041LinearPowerTimesLinearInArccosOfFunctionReductionOnComposedChart])
    (by decide) (by decide) (by decide) (by decide)

private noncomputable def constantExampleHeads : HeadInterpretation ℝ :=
  { HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
      (Heads.rewritesSymbol, Heads.rewritesMeaning)] with
    fn := fun _ _ => (1 / 2), fnDefined := fun _ _ => True }

/-- The printed reduction admits the stationary input `u(x) = 1/2`. -/
example :
    let I := FieldInterpretation.real.withHeadInterpretation constantExampleHeads
    let P := PowerExtension.realWithHeads constantExampleHeads
    let r := rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c) ∧
      DefinedWithPowers I P (fun _ => 1) r.body := by
  have i₁ : intValue? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)
  have i₂ : intValue? (2 : ℝ) = some 2 := (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)
  have h₁ : (1 / 2 : ℝ) ^ (-1 : ℝ) = 2 := by rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have h₂ : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  simp [rubi05_01_06Rule038ArcsinOfFunctionReductionOnComposedChart, zeroOnSource, slopeError, diffX,
    rubi05_01_06Rule038ArcsinOfFunctionReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    evalBodiesAsFunctionsWithPowers, Expr.args, DefinedArguments, evalArguments, DefinedSomewhere,
    Defined, eval, evalBodies, evalBodiesAsFunctions, Heads.rewritesSymbol, Heads.rewritesMeaning,
    Heads.derivativeMeaning, constantExampleHeads, HeadInterpretation.ofList, lookupMeaning,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, i₁, i₂, h₁, h₂]
  norm_num

end OSR.Rubi
