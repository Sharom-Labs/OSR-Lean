module

public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules032To033AndUnreleasedRule027
public import OSR.Toolkit.ZeroPowerIdentity
import OSR.Toolkit.ZeroPowerFactor

@[expose] public section

/-! # Integrands with a factor at order zero -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

noncomputable def zeroFactorSample01020202 : String → ℝ
  | "m" => 0
  | "d" => 2
  | _ => 1

/-- At `m = 0`, omit the zero-order factor, preserving all other factors. -/
def rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor : CalculusRule :=
  { rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor"
    shape := .antiderivRec
    conditions := [.eq (.var "m") (.int 0)]
    result := .var "I1"
    integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))]
    substs := []
    offCutReal := []
    offCutComplex := []
    description := "Integrate the weight without the zero-order factor" }

noncomputable def rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor.heads : List HeadSemantics := []

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor_holds_real :
    rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor.HoldsForAllExponentsWithHeads rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor.heads], fun E _ => ?_⟩
  zero_power_factor_reduce rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients (InterpretationLaws.realWithHeads E)

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor_holds_complex :
    rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor.HoldsForAllExponentsWithHeads rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor.heads], fun E _ => ?_⟩
  zero_power_factor_reduce rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients (InterpretationLaws.complexWithHeads E)

theorem rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor_instance :
  ZeroPowerRealPoint rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients zeroFactorSample01020202 1 := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  · zero_power_real_values [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients, zeroFactorSample01020202]
  · filter_upwards [(Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx
    change 0 < x at hx
    zero_power_real_values [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients, zeroFactorSample01020202]
    exact ⟨Or.inl (by positivity), Or.inr (Or.inl (by positivity))⟩
  · zero_power_real_values [rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficientsZeroPowerFactor, rubi01_02_02_02Rule033XPowerOverQuarticTrinomialExpansionAnyCoefficients, zeroFactorSample01020202]

end OSR.Rubi
