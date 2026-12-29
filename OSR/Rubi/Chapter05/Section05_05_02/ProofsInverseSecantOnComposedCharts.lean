module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules019To022
public import OSR.Toolkit.ComposedReductionSlopes
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-! # Inverse secant and cosecant reductions on their composed charts

The printed primitive has an explicit term and a coefficient of an arbitrary residual
primitive. Test both slopes on the source, not an off-cut test on each subexpression. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

open OSR.Toolkit.ComposedReductionSlopes

/-- Keep the literal residual where the explicit term and its coefficient have the required slopes. -/
def rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_05_02Rule019ArcsecOfFunctionReduction with
    id := "integration.rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:19"
    conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))), (.app2 .add (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.var "x") (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]) (.args [.var "x"])) (.app2 .mul (.int (-1)) (.app2 .add (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))))))]) (.args []),
      .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app1 .arccos (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))), (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))]) (.args [.var "x"]))]) (.args [])] }

noncomputable def rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart_holds_real :
    rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) (by decide) (by decide) (by decide)

theorem rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) (by decide) (by decide) (by decide)

/-- Keep the literal residual where the explicit term and its coefficient have the required slopes. -/
def rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart : CalculusRule :=
  { rubi05_05_02Rule020ArccscOfFunctionReduction with
    id := "integration.rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.2 Miscellaneous inverse secant:20"
    conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))), (.app2 .add (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.var "x") (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))]) (.args [.var "x"])) (.app2 .mul (.int (-1)) (.app2 .add (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))))))]) (.args []),
      .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app1 .arcsin (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))), (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .root (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.int 2)) (.int (-1))))]) (.args [.var "x"]))]) (.args [])] }

noncomputable def rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart_holds_real :
    rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) (by decide) (by decide) (by decide)

theorem rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart_holds_complex :
    rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  exact holds_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_05_02Rule020ArccscOfFunctionReductionOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) (by decide) (by decide) (by decide)

namespace Section05_05_02

noncomputable def constantInverseSecantHeads : HeadInterpretation ℝ :=
  { HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
      (Heads.rewritesSymbol, Heads.rewritesMeaning)] with
    fn := fun _ _ => 2, fnDefined := fun _ _ => True }

end Section05_05_02

open Section05_05_02

/-- The printed reduction admits the stationary input `u(x) = 2`. -/
example :
    let I := FieldInterpretation.real.withHeadInterpretation constantInverseSecantHeads
    let P := PowerExtension.realWithHeads constantInverseSecantHeads
    let r := rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c) ∧
      DefinedWithPowers I P (fun _ => 1) r.body := by
  have i₁ : intValue? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)
  have i₂ : intValue? (2 : ℝ) = some 2 := (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)
  have h₁ : (2 : ℝ) ^ (-1 : ℝ) = 2⁻¹ := by rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have h₂ : (2 : ℝ) ^ (2 : ℝ) = 4 := by rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  simp [rubi05_05_02Rule019ArcsecOfFunctionReductionOnComposedChart,
    rubi05_05_02Rule019ArcsecOfFunctionReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    evalBodiesAsFunctionsWithPowers, Expr.args, DefinedArguments, evalArguments, DefinedSomewhere,
    Defined, eval, evalBodies, evalBodiesAsFunctions, Heads.rewritesSymbol, Heads.rewritesMeaning,
    Heads.derivativeMeaning, constantInverseSecantHeads, HeadInterpretation.ofList, lookupMeaning,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, i₁, i₂, h₁, h₂]
  norm_num

end OSR.Rubi
