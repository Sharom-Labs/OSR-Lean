module

public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules039To076
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules040To060
public import OSR.Toolkit.ZeroPowerIdentity
import OSR.Toolkit.ZeroPowerFactor

@[expose] public section

/-! # Integrands with a factor at order zero -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

noncomputable def zeroFactorSample01020204 : String → ℝ
  | "m" => 0
  | "f" => 2
  | _ => 1

/-- At `m = 0`, omit the zero-order factor, preserving all other factors. -/
def rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor : CalculusRule :=
  { rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor"
    shape := .antiderivRec
    conditions := [.eq (.var "m") (.int 0)]
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))))]
    substs := []
    offCutReal := []
    offCutComplex := []
    description := "Integrate the weight without the zero-order factor" }

noncomputable def rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor_holds_real :
    rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor.heads], fun E _ => ?_⟩
  zero_power_factor_reduce rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients (InterpretationLaws.realWithHeads E)

theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor_holds_complex :
    rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor.heads], fun E _ => ?_⟩
  zero_power_factor_reduce rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients (InterpretationLaws.complexWithHeads E)

theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor_instance :
  ZeroPowerRealPoint rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients zeroFactorSample01020204 1 := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  · zero_power_real_values [rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients, zeroFactorSample01020204]
  · filter_upwards [(Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx
    change 0 < x at hx
    zero_power_real_values [rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients, zeroFactorSample01020204]
    exact ⟨Or.inl (by positivity), Or.inr (Or.inl (by positivity))⟩
  · zero_power_real_values [rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor, rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionAnyCoefficients, zeroFactorSample01020204]

/-- At `m = 0`, omit the zero-order factor, preserving all other factors. -/
def rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor : CalculusRule :=
  { rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor"
    shape := .antiderivRec
    conditions := [.eq (.var "m") (.int 0)]
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1)))))]
    substs := []
    offCutReal := []
    offCutComplex := []
    description := "Integrate the weight without the zero-order factor" }

noncomputable def rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor_holds_real :
    rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor.heads], fun E _ => ?_⟩
  zero_power_factor_reduce rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficients (InterpretationLaws.realWithHeads E)

theorem rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor_holds_complex :
    rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor.heads], fun E _ => ?_⟩
  zero_power_factor_reduce rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficients (InterpretationLaws.complexWithHeads E)

theorem rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor_instance :
  ZeroPowerRealPoint rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficients zeroFactorSample01020204 1 := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  · zero_power_real_values [rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor, rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficients, zeroFactorSample01020204]
  · filter_upwards [(Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx
    change 0 < x at hx
    zero_power_real_values [rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor, rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficients, zeroFactorSample01020204]
    exact ⟨Or.inl (by positivity), Or.inr (Or.inl (by positivity))⟩
  · zero_power_real_values [rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficientsZeroPowerFactor, rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionAnyCoefficients, zeroFactorSample01020204]

end OSR.Rubi
