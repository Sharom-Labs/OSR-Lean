module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules042To043AndUnreleasedRules042To043
public import OSR.Toolkit.ComposedReductionSlopes
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.ComposedReductionSlopes

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts with
    id := "integration.rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m:42"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args [(.var "x")]))))))
      (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args [(.var "x")])))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args [(.var "x")])))))) (diffX (.app2 .mul (.int (-1)) (.var "b")))] }

noncomputable def rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart, rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts, sharedResult, evalWithPowers, DefinedWithPowers, mul_assoc]

theorem rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    simp [rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart, rubi05_01_06Rule042FunctionTimesLinearInArcsinOfFunctionByParts, sharedResult, evalWithPowers, DefinedWithPowers, mul_assoc]

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByParts with
    id := "integration.rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m:43"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args [(.var "x")]))))))
      (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args [(.var "x")])))))) (.app2 .mul (.var "b") (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args [(.var "x")])))))) (diffX (.var "b"))] }

noncomputable def rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

theorem rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_01_06Rule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByParts with
    id := "integration.rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:42"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args [(.var "x")]))))))
      (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args [(.var "x")])))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.fn "u" (.args [(.var "x")])))))) (diffX (.app2 .mul (.int (-1)) (.var "b")))] }

noncomputable def rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

theorem rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_01_06UnreleasedRule042FunctionTimesLinearInArcsinOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

/-- Apply integration by parts on the local chart of the displayed composed factor. -/
def rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart : CalculusRule :=
  { rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByParts with
    id := "integration.rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart"
    legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:43"
    conditions := [zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args [(.var "x")]))))))
      (.app2 .add (diffX (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args [(.var "x")])))))) (.app2 .mul (.var "b") (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.int (-1)))))),
      zeroOnSource (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.fn "u" (.args [(.var "x")])))))) (diffX (.var "b"))] }

noncomputable def rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads : List HeadSemantics := [Heads.derivative, Heads.rewrites]

theorem rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart_holds_real :
    rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.realWithHeads E)
    (derivativeHeadHasItsMeaning_real (by simp [rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_real (by simp [rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

theorem rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart_holds_complex :
    rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.HoldsForAllExponentsWithHeads
      rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  apply holds_shared_on_slopes (PowerDerivativeLaws.complexWithHeads E)
    (derivativeHeadHasItsMeaning_complex (by simp [rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads]) hE)
    (reads_rewrites_complex (by simp [rubi05_01_06UnreleasedRule043FunctionTimesLinearInArccosOfFunctionByPartsOnComposedChart.heads]) hE)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) (by decide)
  · intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro ρ
    exact ⟨Iff.rfl, rfl⟩

end OSR.Rubi
