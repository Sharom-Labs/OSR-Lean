module

public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_03_04Version4_16.StatedVersion4_16Rule041
import OSR.Toolkit.SubstitutionRule

@[expose] public noncomputable section

/-! # Leave polynomial factors unevaluated without shape tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

private def monomialQuadraticSample (k : String) : ℂ :=
  if k = "u0" ∨ k = "u1" ∨ k = "v0" ∨ k = "v1" ∨ k = "w0" ∨ k = "w1"
  then 0 else 1

/-- The residual integrand is unchanged, even with monomial or constant factors. -/
def rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients : CalculusRule :=
  { rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluated with
    id := "integration.rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients"
    conditions := []
    description := "Keep the unevaluated integral without testing the shapes of its factors" }

theorem rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients_holds_real :
    rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients_holds_complex :
    rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

private theorem rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients_instance :
    let r := rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients
    let env := monomialQuadraticSample
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients, rubi01_03_04Version4_16Rule041LinearPowerTimesTwoQuadraticPowersUnevaluated,
    monomialQuadraticSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Function.update, Complex.cpow_natCast, Complex.mem_slitPlane_iff]

end OSR.Rubi
