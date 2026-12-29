module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules037To038AndUnreleasedRules035To036
public import OSR.Toolkit.ComposedReductionSlopes
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.ComposedReductionSlopes

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByParts with
    id := "integration.rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m:37"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
      (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.int (-1)))) (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (diffX (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.int (-1)))))] }

noncomputable def rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart_holds_complex :
    rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

theorem rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart_holds_real :
    rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi07_05_02Rule037FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts with
    id := "integration.rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m:38"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
      (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2)) (.int (-1))))) (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (diffX (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2)) (.int (-1))))))] }

noncomputable def rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart_holds_complex :
    rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    simp [rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart, rubi07_05_02Rule038FunctionTimesLinearInArccschOfFunctionByParts, sharedResult, evalWithPowers, DefinedWithPowers, mul_assoc]

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByParts with
    id := "integration.rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:35"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
      (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.int (-1)))) (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (diffX (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.int (-1)))))] }

noncomputable def rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart_holds_complex :
    rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

theorem rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart_holds_real :
    rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi07_05_02UnreleasedRule035FunctionTimesLinearInArcsechOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByParts with
    id := "integration.rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:36"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
      (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2)) (.int (-1)))) (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (diffX (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2)) (.int (-1)))))] }

noncomputable def rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart_holds_complex :
    rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi07_05_02UnreleasedRule036FunctionTimesLinearInArccschOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

end OSR.Rubi
