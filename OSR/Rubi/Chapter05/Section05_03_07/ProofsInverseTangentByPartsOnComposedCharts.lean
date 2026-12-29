module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules003To079AndUnreleasedRules076To079
public import OSR.Toolkit.ComposedReductionSlopes
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.ComposedReductionSlopes

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts with
    id := "integration.rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:73"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.fn "u" (.args [(.var "x")]))))))
      (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.fn "u" (.args [(.var "x")])))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.fn "u" (.args [(.var "x")])))))) (diffX (.app2 .mul (.int (-1)) (.var "b")))] }

noncomputable def rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart, rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts, sharedResult, evalWithPowers, DefinedWithPowers, mul_assoc]

theorem rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    simp [rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart, rubi05_03_07Rule073FunctionTimesLinearInArctanOfFunctionByParts, sharedResult, evalWithPowers, DefinedWithPowers, mul_assoc]

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByParts with
    id := "integration.rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:74"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
      (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.app2 .mul (.var "b") (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (diffX (.var "b"))] }

noncomputable def rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

theorem rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_03_07Rule074FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByParts with
    id := "integration.rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:76"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.fn "u" (.args [(.var "x")]))))))
      (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.fn "u" (.args [(.var "x")])))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.fn "u" (.args [(.var "x")])))))) (diffX (.app2 .mul (.int (-1)) (.var "b")))] }

noncomputable def rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

theorem rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_03_07UnreleasedRule076FunctionTimesLinearInArctanOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByParts with
    id := "integration.rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:77"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
      (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.app2 .mul (.var "b") (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .add (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (diffX (.var "b"))] }

noncomputable def rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

theorem rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_03_07UnreleasedRule077FunctionTimesLinearInArccotOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

end OSR.Rubi
