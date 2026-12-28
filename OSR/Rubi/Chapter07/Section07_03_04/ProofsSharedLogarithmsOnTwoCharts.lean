module

public import OSR.Rubi.Chapter07.Section07_03_04.ProofsLogarithmsWithoutSelectionConditions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.Nonconstant

@[expose] public noncomputable section

/-! # Moving and stationary logarithms in shared inverse-hyperbolic integrals -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart : CalculusRule :=
  { rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions with
    id := "integration.rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:158"
    conditions := [.ne (.var "g") (.int 0)] }

def rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart.heads : List HeadSemantics := []

theorem rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart.heads rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart .complex :=
  .of_off_all_cuts (by decide) <| holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws
        (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions])

def rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart : CalculusRule :=
  { rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions with
    id := "integration.rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:158"
    offCutComplex := []
    conditions := [.eq (.var "g") (.int 0)] }

def rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart.heads : List HeadSemantics := []

theorem rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart.heads rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart .complex :=
  .of_off_all_cuts (by decide) <| by
    refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart.heads], fun E _ => ?_⟩
    intro env hc x hF Φ hΦ
    simp [rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart, rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hc hF hΦ ⊢
    simp only [hc, zero_mul, add_zero, mul_zero, neg_zero] at hF hΦ ⊢
    have hl : env "f" ≠ 0 := hF.1.2.self_of_nhds
    refine ⟨⟨⟨hF.1.1, hF.2⟩, Filter.Eventually.of_forall (fun _ => ?_)⟩, hF.1.2, ?_⟩
    · exact Or.inl hl
    · convert hΦ.1.const_mul (env "d" + env "e" * (FieldInterpretation.complex.withHeadInterpretation E).ln (env "f")) using 1
      ring

def rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart : CalculusRule :=
  { rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions with
    id := "integration.rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:159"
    conditions := [.ne (.var "g") (.int 0)] }

def rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart.heads : List HeadSemantics := []

theorem rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart.heads rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart .complex :=
  .of_off_all_cuts (by decide) <| holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws
        (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions])

def rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart : CalculusRule :=
  { rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions with
    id := "integration.rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:159"
    offCutComplex := []
    conditions := [.eq (.var "g") (.int 0)] }

def rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart.heads : List HeadSemantics := []

theorem rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart.heads rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart .complex :=
  .of_off_all_cuts (by decide) <| by
    refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart.heads], fun E _ => ?_⟩
    intro env hc x hF Φ hΦ
    simp [rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart, rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hc hF hΦ ⊢
    simp only [hc, zero_mul, add_zero, mul_zero, neg_zero] at hF hΦ ⊢
    have hl : env "f" ≠ 0 := hF.1.2.self_of_nhds
    refine ⟨⟨⟨hF.1.1, hF.2⟩, Filter.Eventually.of_forall (fun _ => ?_)⟩, hF.1.2, ?_⟩
    · exact Or.inl hl
    · convert hΦ.1.const_mul (env "d" + env "e" * (FieldInterpretation.complex.withHeadInterpretation E).ln (env "f")) using 1
      ring

def rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart : CalculusRule :=
  { rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions with
    id := "integration.rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:160"
    conditions := [.ne (.var "g") (.int 0)] }

def rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart.heads : List HeadSemantics := []

theorem rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart.heads rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart .complex :=
  .of_off_all_cuts (by decide) <| holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws
        (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions])

def rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart : CalculusRule :=
  { rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions with
    id := "integration.rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:160"
    offCutComplex := []
    conditions := [.eq (.var "g") (.int 0)] }

def rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart.heads : List HeadSemantics := []

theorem rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart.heads rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart .complex :=
  .of_off_all_cuts (by decide) <| by
    refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart.heads], fun E _ => ?_⟩
    intro env hc x hF Φ hΦ
    simp [rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart, rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hc hF hΦ ⊢
    simp only [hc, zero_mul, add_zero, mul_zero, neg_zero] at hF hΦ ⊢
    have hl : env "f" ≠ 0 := hF.1.2.self_of_nhds
    refine ⟨⟨⟨hF.1.1, hF.2⟩, Filter.Eventually.of_forall (fun _ => ?_)⟩, hF.1.2, ?_⟩
    · exact Or.inl hl
    · convert hΦ.1.const_mul (env "d" + env "e" * (FieldInterpretation.complex.withHeadInterpretation E).ln (env "f")) using 1
      ring

def rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart : CalculusRule :=
  { rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions with
    id := "integration.rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:161"
    conditions := [.ne (.var "g") (.int 0)] }

def rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart.heads : List HeadSemantics := []

theorem rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart.heads rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart .complex :=
  .of_off_all_cuts (by decide) <| holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env _ =>
      rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws
        (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        env (by simp [rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions])

def rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart : CalculusRule :=
  { rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions with
    id := "integration.rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:161"
    offCutComplex := []
    conditions := [.eq (.var "g") (.int 0)] }

def rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart.heads : List HeadSemantics := []

theorem rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart.heads rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart .complex :=
  .of_off_all_cuts (by decide) <| by
    refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart.heads], fun E _ => ?_⟩
    intro env hc x hF Φ hΦ
    simp [rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart, rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hc hF hΦ ⊢
    simp only [hc, zero_mul, add_zero, mul_zero, neg_zero] at hF hΦ ⊢
    have hl : env "f" ≠ 0 := hF.1.2.self_of_nhds
    refine ⟨⟨⟨hF.1.1, hF.2⟩, Filter.Eventually.of_forall (fun _ => ?_)⟩, hF.1.2, ?_⟩
    · exact Or.inl hl
    · convert hΦ.1.const_mul (env "d" + env "e" * (FieldInterpretation.complex.withHeadInterpretation E).ln (env "f")) using 1
      ring

/-- A positive source power and either a moving log or the stationary log of −1. -/
def sharedLogChartSample (stationary reciprocal : Bool) (s : String) : ℂ :=
  if s = "m" then 1/2 else if s = "c" then (if reciprocal then 4 else 1/4)
  else if s = "f" ∧ stationary then -1 else if s = "g" ∧ stationary then 0 else 1

private theorem shared_log_chart_sample_domains (reciprocal : Bool) :
    let z := fun x : ℂ => if reciprocal then (4*x)⁻¹ else x/4
    ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane ∧ 1+x^2 ∈ Complex.slitPlane ∧
      1+z x ∈ Complex.slitPlane ∧ 1-z x ∈ Complex.slitPlane := by
  dsimp only
  let z := fun x : ℂ => if reciprocal then (4*x)⁻¹ else x/4
  have hz : ContinuousAt z (1 : ℂ) := by cases reciprocal <;> dsimp [z] <;> fun_prop (disch := norm_num)
  have hp : ∀ᶠ x : ℂ in 𝓝 1, (1+z x) ∈ Complex.slitPlane :=
    (continuousAt_const.add hz).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by
      cases reciprocal <;> norm_num [z, Complex.mem_slitPlane_iff]))
  have hq : ∀ᶠ x : ℂ in 𝓝 1, (1-z x) ∈ Complex.slitPlane :=
    (continuousAt_const.sub hz).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by
      cases reciprocal <;> norm_num [z, Complex.mem_slitPlane_iff]))
  have hQ : ∀ᶠ x : ℂ in 𝓝 1, 1+x^2 ∈ Complex.slitPlane :=
    (show ContinuousAt (fun x : ℂ => 1+x^2) 1 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  have hX : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
  exact hX.and (hQ.and (hp.and hq))

theorem rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart_instance_complex :
    let R := rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart
    let env := sharedLogChartSample false false
    (∀ c ∈ R.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex R.varyingVariables
        (Function.update env "x" x) (undefinedOnBranchCutsOf R.body R.offCutComplex) := by
  constructor
  · norm_num [rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart, sharedLogChartSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers]
  · filter_upwards [shared_log_chart_sample_domains false] with x ⟨hx, hQ, hp, hq⟩
    norm_num [rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart, rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts, sharedLogChartSample, HasValueOffCuts,
      undefinedOnBranchCutsOf, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
      PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hQ, hx, hQ, Complex.cpow_natCast, Complex.cpow_neg_one,
      sub_eq_add_neg, div_eq_mul_inv, mul_comm (1/4 : ℂ)] at hp hq ⊢
    tauto

theorem rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart_instance_complex :
    let R := rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart
    let env := sharedLogChartSample true false
    (∀ c ∈ R.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex R.varyingVariables
        (Function.update env "x" x) (undefinedOnBranchCutsOf R.body R.offCutComplex) := by
  constructor
  · norm_num [rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart, sharedLogChartSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers]
  · filter_upwards [shared_log_chart_sample_domains false] with x ⟨hx, hQ, hp, hq⟩
    norm_num [rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart, rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts, sharedLogChartSample, HasValueOffCuts,
      undefinedOnBranchCutsOf, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
      PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hQ, hx, hQ, Complex.cpow_natCast, Complex.cpow_neg_one,
      sub_eq_add_neg, div_eq_mul_inv, mul_comm (1/4 : ℂ)] at hp hq ⊢
    tauto

theorem rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart_instance_complex :
    let R := rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart
    let env := sharedLogChartSample false true
    (∀ c ∈ R.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex R.varyingVariables
        (Function.update env "x" x) (undefinedOnBranchCutsOf R.body R.offCutComplex) := by
  constructor
  · norm_num [rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart, sharedLogChartSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers]
  · filter_upwards [shared_log_chart_sample_domains true] with x ⟨hx, hQ, hp, hq⟩
    norm_num [rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart, rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts, sharedLogChartSample, HasValueOffCuts,
      undefinedOnBranchCutsOf, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
      PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hQ, hx, hQ, Complex.cpow_natCast, Complex.cpow_neg_one,
      sub_eq_add_neg, div_eq_mul_inv, mul_comm (1/4 : ℂ)] at hp hq ⊢
    tauto

theorem rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart_instance_complex :
    let R := rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart
    let env := sharedLogChartSample true true
    (∀ c ∈ R.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex R.varyingVariables
        (Function.update env "x" x) (undefinedOnBranchCutsOf R.body R.offCutComplex) := by
  constructor
  · norm_num [rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart, sharedLogChartSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers]
  · filter_upwards [shared_log_chart_sample_domains true] with x ⟨hx, hQ, hp, hq⟩
    norm_num [rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart, rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts, sharedLogChartSample, HasValueOffCuts,
      undefinedOnBranchCutsOf, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
      PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hQ, hx, hQ, Complex.cpow_natCast, Complex.cpow_neg_one,
      sub_eq_add_neg, div_eq_mul_inv, mul_comm (1/4 : ℂ)] at hp hq ⊢
    tauto

theorem rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart_instance_complex :
    let R := rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart
    let env := sharedLogChartSample false false
    (∀ c ∈ R.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex R.varyingVariables
        (Function.update env "x" x) (undefinedOnBranchCutsOf R.body R.offCutComplex) := by
  constructor
  · norm_num [rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart, sharedLogChartSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers]
  · filter_upwards [shared_log_chart_sample_domains false] with x ⟨hx, hQ, hp, hq⟩
    norm_num [rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnMovingLogChart, rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts, sharedLogChartSample, HasValueOffCuts,
      undefinedOnBranchCutsOf, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
      PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hQ, hx, hQ, Complex.cpow_natCast, Complex.cpow_neg_one,
      sub_eq_add_neg, div_eq_mul_inv, mul_comm (1/4 : ℂ)] at hp hq ⊢
    tauto

theorem rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart_instance_complex :
    let R := rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart
    let env := sharedLogChartSample true false
    (∀ c ∈ R.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex R.varyingVariables
        (Function.update env "x" x) (undefinedOnBranchCutsOf R.body R.offCutComplex) := by
  constructor
  · norm_num [rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart, sharedLogChartSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers]
  · filter_upwards [shared_log_chart_sample_domains false] with x ⟨hx, hQ, hp, hq⟩
    norm_num [rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsOnStationaryLogChart, rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts, sharedLogChartSample, HasValueOffCuts,
      undefinedOnBranchCutsOf, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
      PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hQ, hx, hQ, Complex.cpow_natCast, Complex.cpow_neg_one,
      sub_eq_add_neg, div_eq_mul_inv, mul_comm (1/4 : ℂ)] at hp hq ⊢
    tauto

theorem rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart_instance_complex :
    let R := rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart
    let env := sharedLogChartSample false true
    (∀ c ∈ R.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex R.varyingVariables
        (Function.update env "x" x) (undefinedOnBranchCutsOf R.body R.offCutComplex) := by
  constructor
  · norm_num [rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart, sharedLogChartSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers]
  · filter_upwards [shared_log_chart_sample_domains true] with x ⟨hx, hQ, hp, hq⟩
    norm_num [rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnMovingLogChart, rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts, sharedLogChartSample, HasValueOffCuts,
      undefinedOnBranchCutsOf, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
      PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hQ, hx, hQ, Complex.cpow_natCast, Complex.cpow_neg_one,
      sub_eq_add_neg, div_eq_mul_inv, mul_comm (1/4 : ℂ)] at hp hq ⊢
    tauto

theorem rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart_instance_complex :
    let R := rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart
    let env := sharedLogChartSample true true
    (∀ c ∈ R.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex R.varyingVariables
        (Function.update env "x" x) (undefinedOnBranchCutsOf R.body R.offCutComplex) := by
  constructor
  · norm_num [rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart, sharedLogChartSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers]
  · filter_upwards [shared_log_chart_sample_domains true] with x ⟨hx, hQ, hp, hq⟩
    norm_num [rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsOnStationaryLogChart, rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts, sharedLogChartSample, HasValueOffCuts,
      undefinedOnBranchCutsOf, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
      PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hQ, hx, hQ, Complex.cpow_natCast, Complex.cpow_neg_one,
      sub_eq_add_neg, div_eq_mul_inv, mul_comm (1/4 : ℂ)] at hp hq ⊢
    tauto

end OSR.Rubi
