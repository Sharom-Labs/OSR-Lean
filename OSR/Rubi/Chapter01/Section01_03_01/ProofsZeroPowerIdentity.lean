module

public import OSR.Rubi.Chapter01.Section01_03_01.StatedRules004To015
public import OSR.Toolkit.ZeroPowerIdentity

@[expose] public section

/-! # The closed form at exponent zero -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

noncomputable def zeroCubicPowerSample : String → ℝ
  | "m" | "p" => 0
  | "b" => 3
  | _ => 1

/-- At `p = 0` the integrand is one wherever the original power is defined. -/
def rubi01_03_01Rule004CubicPowerRewritingAnyCoefficientsZeroPower : CalculusRule :=
  { rubi01_03_01Rule004CubicPowerRewritingAnyCoefficients with
    id := "integration.rubi01_03_01Rule004CubicPowerRewritingAnyCoefficientsZeroPower"
    shape := .antideriv
    conditions := [.eq (.var "p") (.int 0)]
    result := .var "x"
    integrals := []
    substs := []
    offCutReal := []
    offCutComplex := []
    description := "Closed form at zero power order" }

noncomputable def rubi01_03_01Rule004CubicPowerRewritingAnyCoefficientsZeroPower.heads : List HeadSemantics := []

theorem rubi01_03_01Rule004CubicPowerRewritingAnyCoefficientsZeroPower_holds_real :
    rubi01_03_01Rule004CubicPowerRewritingAnyCoefficientsZeroPower.HoldsForAllExponentsWithHeads rubi01_03_01Rule004CubicPowerRewritingAnyCoefficientsZeroPower.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule004CubicPowerRewritingAnyCoefficientsZeroPower.heads], fun E _ => ?_⟩
  exact zero_power_identity (InterpretationLaws.realWithHeads E) (by decide)

theorem rubi01_03_01Rule004CubicPowerRewritingAnyCoefficientsZeroPower_holds_complex :
    rubi01_03_01Rule004CubicPowerRewritingAnyCoefficientsZeroPower.HoldsForAllExponentsWithHeads rubi01_03_01Rule004CubicPowerRewritingAnyCoefficientsZeroPower.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule004CubicPowerRewritingAnyCoefficientsZeroPower.heads], fun E _ => ?_⟩
  exact zero_power_identity (InterpretationLaws.complexWithHeads E) (by decide)

theorem rubi01_03_01Rule004CubicPowerRewritingAnyCoefficientsZeroPower_instance :
    ZeroPowerRealPoint rubi01_03_01Rule004CubicPowerRewritingAnyCoefficientsZeroPower rubi01_03_01Rule004CubicPowerRewritingAnyCoefficients zeroCubicPowerSample 1 := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  all_goals try (solve | zero_power_real_values [rubi01_03_01Rule004CubicPowerRewritingAnyCoefficientsZeroPower, rubi01_03_01Rule004CubicPowerRewritingAnyCoefficients, zeroCubicPowerSample])
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
  change 0 < x at hx
  zero_power_real_values [rubi01_03_01Rule004CubicPowerRewritingAnyCoefficientsZeroPower, rubi01_03_01Rule004CubicPowerRewritingAnyCoefficients, zeroCubicPowerSample]
  exact Or.inl (by positivity)

end OSR.Rubi
