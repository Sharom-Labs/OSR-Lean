module

public import OSR.Rubi.Chapter01.Section01_02_02_06.StatedRules001To007AndUnreleasedRules007To009AndVersion4_16Rule003
import OSR.Toolkit.ZeroPowerFactor

@[expose] public section

/-! # Integrands with a factor at order zero -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def zeroFactorPolynomialHeads : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

noncomputable def zeroFactorSample01020206 : String → ℝ
  | "m" => 0
  | _ => 1

/-- At `m = 0`, omit the zero-order factor, preserving all other factors. -/
def rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor : CalculusRule :=
  { rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction with
    id := "integration.rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor"
    shape := .antiderivRec
    conditions := [.eq (.var "m") (.int 0)]
    result := .var "I1"
    integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [ (.pow (.var "x") (.int 2)) ])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
    substs := []
    offCutReal := []
    offCutComplex := []
    description := "Integrate the weight without the zero-order factor" }

noncomputable def rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor.heads : List HeadSemantics := []

theorem rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor_holds_real :
    rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor.heads], fun E _ => ?_⟩
  zero_power_factor_reduce rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction (InterpretationLaws.realWithHeads E)

theorem rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor_holds_complex :
    rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor.heads], fun E _ => ?_⟩
  zero_power_factor_reduce rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction (InterpretationLaws.complexWithHeads E)

theorem rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor_instance :
  let I := FieldInterpretation.real.withHeadInterpretation zeroFactorPolynomialHeads
  let P := PowerExtension.realWithHeads zeroFactorPolynomialHeads
  (∀ c ∈ rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor.conditions, ConditionHoldsWithPowers I P zeroFactorSample01020206 c) ∧
    (∀ᶠ x : ℝ in 𝓝 2, DefinedWithPowers I P (Function.update zeroFactorSample01020206 "x" x) rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor.body) ∧
    ¬ (∀ c ∈ rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.conditions, ConditionHoldsWithPowers I P zeroFactorSample01020206 c) := by
  refine ⟨?_, ?_, ?_⟩
  · zero_power_real_values [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction, zeroFactorSample01020206]
  · filter_upwards [(Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))] with x hx
    change 0 < x at hx
    zero_power_real_values [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction, zeroFactorSample01020206]
    simp [zeroFactorPolynomialHeads] at *
    exact ⟨Or.inl hx, Or.inl (by positivity)⟩
  · zero_power_real_values [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReductionZeroPowerFactor, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction, zeroFactorSample01020206]

end OSR.Rubi
