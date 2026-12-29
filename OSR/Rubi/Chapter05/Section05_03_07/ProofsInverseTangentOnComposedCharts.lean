module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules003To079AndUnreleasedRules076To079
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules071To072
public import OSR.Toolkit.ComposedReductionSlopes
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.ComposedReductionSlopes

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_03_07Rule069ArctanOfFunctionReduction with
    id := "integration.rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:67"
    conditions := [zeroOnSource (.app1 .arctan (.fn "u" (.args [(.var "x")])))
      (slopeError (.app1 .arctan (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.var "x") (.app1 .arctan (.fn "u" (.args [(.var "x")])))) (.int (-1)) (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int (-1))))),
      zeroOnSource (.app1 .arctan (.fn "u" (.args [(.var "x")]))) (diffX (.int (-1)))] }

noncomputable def rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) (by decide) (by decide) (by decide)

theorem rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart_holds_real :
    rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) (by decide) (by decide) (by decide)

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_03_07Rule070ArccotOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_03_07Rule070ArccotOfFunctionReduction with
    id := "integration.rubi05_03_07Rule070ArccotOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:68"
    conditions := [zeroOnSource (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
      (slopeError (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.var "x") (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 1) (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int (-1)))))] }

noncomputable def rubi05_03_07Rule070ArccotOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_03_07Rule070ArccotOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_03_07Rule070ArccotOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule070ArccotOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule070ArccotOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slope_add_residual (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule070ArccotOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_03_07Rule070ArccotOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self
    (by decide) (by decide)

theorem rubi05_03_07Rule070ArccotOfFunctionReductionOnComposedChart_holds_real :
    rubi05_03_07Rule070ArccotOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule070ArccotOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule070ArccotOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slope_add_residual (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule070ArccotOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_03_07Rule070ArccotOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self
    (by decide) (by decide)

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReduction with
    id := "integration.rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:69"
    conditions := [zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.fn "u" (.args [(.var "x")]))))))
      (weightedSlope (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.fn "u" (.args [(.var "x")])))))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int (-1))))),
      zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.fn "u" (.args [(.var "x")])))))) (diffX (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))),
      .ne up (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_weighted_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart])
    (by decide) (by decide) (by decide) (by decide)

theorem rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart_holds_real :
    rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_weighted_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [rubi05_03_07Rule071LinearPowerTimesLinearInArctanOfFunctionReductionOnComposedChart])
    (by decide) (by decide) (by decide) (by decide)

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReduction with
    id := "integration.rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:70"
    conditions := [zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
      (weightedSlope (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))
        (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int (-1))))),
      zeroOnSource (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (diffX (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1))))),
      .ne up (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_weighted_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart])
    (by decide) (by decide) (by decide) (by decide)

theorem rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart_holds_real :
    rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_weighted_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp [rubi05_03_07Rule072LinearPowerTimesLinearInArccotOfFunctionReductionOnComposedChart])
    (by decide) (by decide) (by decide) (by decide)

private noncomputable def constantExampleHeads : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
      (Heads.rewritesSymbol, Heads.rewritesMeaning)] with
    fn := fun _ _ => (1 / 2), fnDefined := fun _ _ => True }

/-- The printed reduction admits the stationary input `u(x) = 1/2`. -/
example :
    let I := FieldInterpretation.complex.withHeadInterpretation constantExampleHeads
    let P := PowerExtension.complexWithHeads constantExampleHeads
    let r := rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c) ∧
      DefinedWithPowers I P (fun _ => 1) r.body := by
  have i₁ : intValue? (-1 : ℂ) = some (-1) := (FieldInterpretation.complex.toInt?_eq _ _).2 (by norm_num)
  have i₂ : intValue? (2 : ℂ) = some 2 := (FieldInterpretation.complex.toInt?_eq _ _).2 (by norm_num)
  simp [rubi05_03_07Rule069ArctanOfFunctionReductionOnComposedChart, zeroOnSource, slopeError, diffX,
    rubi05_03_07Rule069ArctanOfFunctionReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    evalBodiesAsFunctionsWithPowers, Expr.args, DefinedArguments, evalArguments, DefinedSomewhere,
    Defined, eval, evalBodies, evalBodiesAsFunctions, Heads.rewritesSymbol, Heads.rewritesMeaning,
    Heads.derivativeMeaning, constantExampleHeads, HeadInterpretation.ofList, lookupMeaning,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    PowerExtension.complex, i₁, i₂]
  norm_num [Complex.mem_slitPlane_iff]

end OSR.Rubi
