module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_02.ProofsLeadingMonomialPrimitive
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public noncomputable section

/-! # Apply the leading-monomial primitive to the 4.16 list entry -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

/-- With both higher coefficients zero, keep the square root intact and integrate the leading monomial. -/
def rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive : CalculusRule :=
  { rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting with
    id := "integration.rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive"
    shape := .antideriv
    conditions := rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive.conditions
    result := rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive.result
    integrals := []
    offCutComplex := []
    description := "Integrate the leading monomial without splitting its power" }

theorem rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive_holds_complex :
    rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive_holds_off_all_cuts

theorem rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive_instance :
    let r := rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive
    (∀ c ∈ r.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex leadingMonomialSample004 c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex leadingMonomialSample004 r.body :=
  rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingMonomialPrimitive_instance

end OSR.Rubi
