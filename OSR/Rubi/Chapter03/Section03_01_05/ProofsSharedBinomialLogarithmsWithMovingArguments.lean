module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules003To050AndUnreleasedRules042To057
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_01_05.ProofsWithoutSelectionConditions
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.Nonconstant

/-! # Shared-integral parts on moving logarithm charts -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The negative half order is allowed, including in the weighted rules. -/
def sharedBinomialLogSample (s : String) : ℂ := if s = "p" ∨ s = "q" then -(1/2) else 1

private theorem sharedBinomialLogSample_near : ∀ᶠ x : ℂ in 𝓝 1,
    x ∈ Complex.slitPlane ∧ 1 + x ∈ Complex.slitPlane ∧ 1 + Complex.log x ∈ Complex.slitPlane := by
  have hX : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
  have hB : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ∈ Complex.slitPlane :=
    (show ContinuousAt (fun x : ℂ => 1 + x) 1 by fun_prop) (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  have hU : ∀ᶠ x : ℂ in 𝓝 1, 1 + Complex.log x ∈ Complex.slitPlane :=
    (show ContinuousAt (fun x : ℂ => 1 + Complex.log x) 1 from
      continuousAt_const.add (continuousAt_clog (by simp))) (Complex.isOpen_slitPlane.mem_nhds (by simp))
  exact hX.and (hB.and hU)

def rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart : CalculusRule :=
  { rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts with
    id := "integration.rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:3"
    conditions := [.ne (.var "n") (.int 0)] }


def rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart.heads : List HeadSemantics := rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads

theorem rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart_holds_complex : rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart.HoldsForAllExponentsWithHeads rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart.heads, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions])

theorem rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart_instance :
    (∀ c ∈ rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex sharedBinomialLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart.varyingVariables (Function.update sharedBinomialLogSample "x" x) rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    all_goals norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sharedBinomialLogSample]
  · filter_upwards [sharedBinomialLogSample_near] with x ⟨hx, hB, hU⟩
    norm_num [rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts, sharedBinomialLogSample,
      HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      Complex.cpow_one, hx, hB, hU, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hB]

def rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart : CalculusRule :=
  { rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:43"
    conditions := [.ne (.var "n") (.int 0)] }


def rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads : List HeadSemantics := rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart_holds_complex : rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.HoldsForAllExponentsWithHeads rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions])

theorem rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart_instance :
    (∀ c ∈ rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex sharedBinomialLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.varyingVariables (Function.update sharedBinomialLogSample "x" x) rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    all_goals norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sharedBinomialLogSample]
  · filter_upwards [sharedBinomialLogSample_near] with x ⟨hx, hB, hU⟩
    norm_num [rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, sharedBinomialLogSample,
      HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      Complex.cpow_one, hx, hB, hU, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hB]

def rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart : CalculusRule :=
  { rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:42"
    conditions := [.ne (.var "n") (.int 0), .ne (.var "f") (.int 0), .ne (.var "m") (.int 0), .ne (.var "r") (.int 0)] }


def rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads : List HeadSemantics := rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart_holds_complex : rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.HoldsForAllExponentsWithHeads rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads, rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions])

theorem rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart_instance :
    (∀ c ∈ rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex sharedBinomialLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.varyingVariables (Function.update sharedBinomialLogSample "x" x) rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp [rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart] at hc
    rcases hc with rfl | rfl | rfl | rfl
    all_goals norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sharedBinomialLogSample]
  · filter_upwards [sharedBinomialLogSample_near] with x ⟨hx, hB, hU⟩
    norm_num [rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart, rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, sharedBinomialLogSample,
      HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      Complex.cpow_one, hx, hB, hU, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hB]

def rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart : CalculusRule :=
  { rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:43"
    conditions := [.ne (.var "n") (.int 0), .ne (.var "f") (.int 0), .ne (.var "m") (.int 0), .ne (.var "r") (.int 0)] }


def rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads : List HeadSemantics := rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart_holds_complex : rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.HoldsForAllExponentsWithHeads rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads, rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions])

theorem rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart_instance :
    (∀ c ∈ rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex sharedBinomialLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.varyingVariables (Function.update sharedBinomialLogSample "x" x) rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp [rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart] at hc
    rcases hc with rfl | rfl | rfl | rfl
    all_goals norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sharedBinomialLogSample]
  · filter_upwards [sharedBinomialLogSample_near] with x ⟨hx, hB, hU⟩
    norm_num [rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart, rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, sharedBinomialLogSample,
      HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      Complex.cpow_one, hx, hB, hU, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hB]

def rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart : CalculusRule :=
  { rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:48"
    conditions := [.ne (.var "n") (.int 0), .ne (.var "f") (.int 0), .ne (.var "m") (.int 0), .ne (.var "r") (.int 0)] }


def rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads : List HeadSemantics := rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart_holds_complex : rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.HoldsForAllExponentsWithHeads rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads, rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions])

theorem rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart_instance :
    (∀ c ∈ rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex sharedBinomialLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.varyingVariables (Function.update sharedBinomialLogSample "x" x) rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp [rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart] at hc
    rcases hc with rfl | rfl | rfl | rfl
    all_goals norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sharedBinomialLogSample]
  · filter_upwards [sharedBinomialLogSample_near] with x ⟨hx, hB, hU⟩
    norm_num [rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart, rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts, sharedBinomialLogSample,
      HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      Complex.cpow_one, hx, hB, hU, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hB]

def rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart : CalculusRule :=
  { rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:49"
    conditions := [.ne (.var "n") (.int 0), .ne (.var "f") (.int 0), .ne (.var "m") (.int 0)] }


def rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads : List HeadSemantics := rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart_holds_complex : rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.HoldsForAllExponentsWithHeads rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads, rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions])

theorem rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart_instance :
    (∀ c ∈ rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex sharedBinomialLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.varyingVariables (Function.update sharedBinomialLogSample "x" x) rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp [rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart] at hc
    rcases hc with rfl | rfl | rfl
    all_goals norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sharedBinomialLogSample]
  · filter_upwards [sharedBinomialLogSample_near] with x ⟨hx, hB, hU⟩
    norm_num [rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart, rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts, sharedBinomialLogSample,
      HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      Complex.cpow_one, hx, hB, hU, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hB]

def rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart : CalculusRule :=
  { rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:50"
    conditions := [.ne (.var "n") (.int 0), .ne (.var "f") (.int 0), .ne (.var "m") (.int 0), .ne (.var "r") (.int 0)] }


def rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads : List HeadSemantics := rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart_holds_complex : rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.HoldsForAllExponentsWithHeads rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads, rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions])

theorem rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart_instance :
    (∀ c ∈ rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex sharedBinomialLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.varyingVariables (Function.update sharedBinomialLogSample "x" x) rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp [rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart] at hc
    rcases hc with rfl | rfl | rfl | rfl
    all_goals norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sharedBinomialLogSample]
  · filter_upwards [sharedBinomialLogSample_near] with x ⟨hx, hB, hU⟩
    norm_num [rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart, rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, sharedBinomialLogSample,
      HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      Complex.cpow_one, hx, hB, hU, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hB]

def rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart : CalculusRule :=
  { rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts with
    id := "integration.rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:42"
    conditions := [.ne (.var "n") (.int 0)] }


def rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart.heads : List HeadSemantics := rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads

theorem rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart_holds_complex : rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart.heads, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions])

theorem rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart_instance :
    (∀ c ∈ rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex sharedBinomialLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart.varyingVariables (Function.update sharedBinomialLogSample "x" x) rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    all_goals norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sharedBinomialLogSample]
  · filter_upwards [sharedBinomialLogSample_near] with x ⟨hx, hB, hU⟩
    norm_num [rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithMovingLogarithmChart, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts, sharedBinomialLogSample,
      HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      Complex.cpow_one, hx, hB, hU, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hB]

def rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart : CalculusRule :=
  { rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:53"
    conditions := [.ne (.var "n") (.int 0), .ne (.var "f") (.int 0), .ne (.var "m") (.int 0), .ne (.var "r") (.int 0)] }


def rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads : List HeadSemantics := rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart_holds_complex : rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads, rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions])

theorem rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart_instance :
    (∀ c ∈ rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex sharedBinomialLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.varyingVariables (Function.update sharedBinomialLogSample "x" x) rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp [rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart] at hc
    rcases hc with rfl | rfl | rfl | rfl
    all_goals norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sharedBinomialLogSample]
  · filter_upwards [sharedBinomialLogSample_near] with x ⟨hx, hB, hU⟩
    norm_num [rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart, rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, sharedBinomialLogSample,
      HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      Complex.cpow_one, hx, hB, hU, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hB]

def rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart : CalculusRule :=
  { rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:54"
    conditions := [.ne (.var "n") (.int 0), .ne (.var "f") (.int 0), .ne (.var "m") (.int 0), .ne (.var "r") (.int 0)] }


def rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads : List HeadSemantics := rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart_holds_complex : rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads, rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions])

theorem rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart_instance :
    (∀ c ∈ rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex sharedBinomialLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.varyingVariables (Function.update sharedBinomialLogSample "x" x) rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp [rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart] at hc
    rcases hc with rfl | rfl | rfl | rfl
    all_goals norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sharedBinomialLogSample]
  · filter_upwards [sharedBinomialLogSample_near] with x ⟨hx, hB, hU⟩
    norm_num [rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart, rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, sharedBinomialLogSample,
      HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      Complex.cpow_one, hx, hB, hU, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hB]

def rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart : CalculusRule :=
  { rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:55"
    conditions := [.ne (.var "n") (.int 0), .ne (.var "f") (.int 0), .ne (.var "m") (.int 0), .ne (.var "r") (.int 0)] }


def rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads : List HeadSemantics := rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart_holds_complex : rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads, rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions])

theorem rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart_instance :
    (∀ c ∈ rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex sharedBinomialLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.varyingVariables (Function.update sharedBinomialLogSample "x" x) rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp [rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart] at hc
    rcases hc with rfl | rfl | rfl | rfl
    all_goals norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sharedBinomialLogSample]
  · filter_upwards [sharedBinomialLogSample_near] with x ⟨hx, hB, hU⟩
    norm_num [rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithMovingLogarithmChart, rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts, sharedBinomialLogSample,
      HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      Complex.cpow_one, hx, hB, hU, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hB]

def rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart : CalculusRule :=
  { rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:56"
    conditions := [.ne (.var "n") (.int 0), .ne (.var "f") (.int 0), .ne (.var "m") (.int 0)] }


def rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads : List HeadSemantics := rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart_holds_complex : rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.heads, rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions])

theorem rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart_instance :
    (∀ c ∈ rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex sharedBinomialLogSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
      rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.varyingVariables (Function.update sharedBinomialLogSample "x" x) rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp [rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart] at hc
    rcases hc with rfl | rfl | rfl
    all_goals norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sharedBinomialLogSample]
  · filter_upwards [sharedBinomialLogSample_near] with x ⟨hx, hB, hU⟩
    norm_num [rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithMovingLogarithmChart, rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts, sharedBinomialLogSample,
      HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex,
      Complex.cpow_one, hx, hB, hU, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hB]

end OSR.Rubi
