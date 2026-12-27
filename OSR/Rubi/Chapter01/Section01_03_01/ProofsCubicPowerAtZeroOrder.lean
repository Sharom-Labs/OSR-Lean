module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_03_01.StatedRules004To015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.Toolkit

@[expose] public noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

/-- At zero order the cubic and all its factors drop out; no roots or divisors are needed. -/
def rubi01_03_01Rule004CubicPowerRewritingZeroOrder : CalculusRule :=
  { rubi01_03_01Rule004CubicPowerRewritingAnyCoefficients with
    id := "integration.rubi01_03_01Rule004CubicPowerRewritingZeroOrder"
    shape := .antideriv
    conditions := [.eq (.var "p") (.int 0)]
    result := .var "x"
    integrals := []
    description := "Integrate the zero power of a cubic without factoring it" }

private theorem cubic_power_zero_order {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    let r := rubi01_03_01Rule004CubicPowerRewritingZeroOrder
    AntiderivativeHoldsForAllExponents I P "x" r.conditions r.body r.result := by
  dsimp only
  intro env hc t hF
  simp [rubi01_03_01Rule004CubicPowerRewritingZeroOrder,
    rubi01_03_01Rule004CubicPowerRewritingAnyCoefficients,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc ⊢
  have hp (v : 𝕜) : P.pow v (env "p") = 1 := by
    rw [show env "p" = 0 by tauto]
    simpa using K.pow_int v 0
  simpa only [hp] using hasDerivAt_id' t

theorem rubi01_03_01Rule004CubicPowerRewritingZeroOrder_holds_real :
    rubi01_03_01Rule004CubicPowerRewritingZeroOrder.HoldsForAllExponents .real :=
  cubic_power_zero_order PowerDerivativeLaws.real

theorem rubi01_03_01Rule004CubicPowerRewritingZeroOrder_holds_complex :
    rubi01_03_01Rule004CubicPowerRewritingZeroOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  cubic_power_zero_order PowerDerivativeLaws.complex

/-- The constant cubic 1 needs no Cardano parameters at zero order. -/
theorem rubi01_03_01Rule004CubicPowerRewritingZeroOrder_instance :
    let r := rubi01_03_01Rule004CubicPowerRewritingZeroOrder
    let env : String → ℂ := fun k => if k = "a" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi01_03_01Rule004CubicPowerRewritingZeroOrder,
    rubi01_03_01Rule004CubicPowerRewritingAnyCoefficients, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex]

end OSR.Rubi
