module

public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_04_02.StatedRule017
public import OSR.Rubi.Chapter01.Section01_04_02.StatedRules013To016
import OSR.Toolkit.SubstitutionRule

@[expose] public noncomputable section

/-! # Leave polynomial factors unevaluated without shape tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

private def monomialQuadraticSample (k : String) : ℂ :=
  if k = "u0" ∨ k = "u1" ∨ k = "v0" ∨ k = "v1" ∨ k = "w0" ∨ k = "w1"
  then 0 else 1

/-- The residual integrand is unchanged, even with monomial or constant factors. -/
def rubi01_04_02Rule013QuadraticPowerUnevaluatedAnyCoefficients : CalculusRule :=
  { rubi01_04_02Rule013QuadraticPowerUnevaluated with
    id := "integration.rubi01_04_02Rule013QuadraticPowerUnevaluatedAnyCoefficients"
    conditions := []
    description := "Keep the unevaluated integral without testing the shapes of its factors" }

theorem rubi01_04_02Rule013QuadraticPowerUnevaluatedAnyCoefficients_holds_real :
    rubi01_04_02Rule013QuadraticPowerUnevaluatedAnyCoefficients.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_04_02Rule013QuadraticPowerUnevaluatedAnyCoefficients_holds_complex :
    rubi01_04_02Rule013QuadraticPowerUnevaluatedAnyCoefficients.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

private theorem rubi01_04_02Rule013QuadraticPowerUnevaluatedAnyCoefficients_instance :
    let r := rubi01_04_02Rule013QuadraticPowerUnevaluatedAnyCoefficients
    let env := monomialQuadraticSample
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi01_04_02Rule013QuadraticPowerUnevaluatedAnyCoefficients, rubi01_04_02Rule013QuadraticPowerUnevaluated,
    monomialQuadraticSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Function.update, Complex.cpow_natCast, Complex.mem_slitPlane_iff]

/-- The residual integrand is unchanged, even with monomial or constant factors. -/
def rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluatedAnyCoefficients : CalculusRule :=
  { rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluated with
    id := "integration.rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluatedAnyCoefficients"
    conditions := []
    description := "Keep the unevaluated integral without testing the shapes of its factors" }

theorem rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluatedAnyCoefficients_holds_real :
    rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluatedAnyCoefficients.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluatedAnyCoefficients_holds_complex :
    rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluatedAnyCoefficients.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

private theorem rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluatedAnyCoefficients_instance :
    let r := rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluatedAnyCoefficients
    let env := (Function.update monomialQuadraticSample "u1" 1)
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluatedAnyCoefficients, rubi01_04_02Rule014LinearPowerTimesQuadraticPowerUnevaluated,
    monomialQuadraticSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Function.update, Complex.cpow_natCast, Complex.mem_slitPlane_iff]

/-- The residual integrand is unchanged, even with monomial or constant factors. -/
def rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedAnyCoefficients : CalculusRule :=
  { rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluated with
    id := "integration.rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedAnyCoefficients"
    conditions := []
    description := "Keep the unevaluated integral without testing the shapes of its factors" }

theorem rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedAnyCoefficients_holds_real :
    rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedAnyCoefficients.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedAnyCoefficients_holds_complex :
    rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedAnyCoefficients.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

private theorem rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedAnyCoefficients_instance :
    let r := rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedAnyCoefficients
    let env := (Function.update (Function.update monomialQuadraticSample "u1" 1) "v1" 1)
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedAnyCoefficients, rubi01_04_02Rule015TwoLinearPowersTimesQuadraticPowerUnevaluated,
    monomialQuadraticSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Function.update, Complex.cpow_natCast, Complex.mem_slitPlane_iff]

/-- The residual integrand is unchanged, even with monomial or constant factors. -/
def rubi01_04_02Rule016TwoQuadraticPowersUnevaluatedAnyCoefficients : CalculusRule :=
  { rubi01_04_02Rule016TwoQuadraticPowersUnevaluated with
    id := "integration.rubi01_04_02Rule016TwoQuadraticPowersUnevaluatedAnyCoefficients"
    conditions := []
    description := "Keep the unevaluated integral without testing the shapes of its factors" }

theorem rubi01_04_02Rule016TwoQuadraticPowersUnevaluatedAnyCoefficients_holds_real :
    rubi01_04_02Rule016TwoQuadraticPowersUnevaluatedAnyCoefficients.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_04_02Rule016TwoQuadraticPowersUnevaluatedAnyCoefficients_holds_complex :
    rubi01_04_02Rule016TwoQuadraticPowersUnevaluatedAnyCoefficients.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

private theorem rubi01_04_02Rule016TwoQuadraticPowersUnevaluatedAnyCoefficients_instance :
    let r := rubi01_04_02Rule016TwoQuadraticPowersUnevaluatedAnyCoefficients
    let env := monomialQuadraticSample
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi01_04_02Rule016TwoQuadraticPowersUnevaluatedAnyCoefficients, rubi01_04_02Rule016TwoQuadraticPowersUnevaluated,
    monomialQuadraticSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Function.update, Complex.cpow_natCast, Complex.mem_slitPlane_iff]

/-- The residual integrand is unchanged, even with monomial or constant factors. -/
def rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients : CalculusRule :=
  { rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluated with
    id := "integration.rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients"
    conditions := []
    description := "Keep the unevaluated integral without testing the shapes of its factors" }

theorem rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients_holds_real :
    rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients_holds_complex :
    rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

private theorem rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients_instance :
    let r := rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients
    let env := monomialQuadraticSample
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluatedAnyCoefficients, rubi01_04_02Rule017LinearPowerTimesTwoQuadraticPowersUnevaluated,
    monomialQuadraticSample, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Function.update, Complex.cpow_natCast, Complex.mem_slitPlane_iff]

end OSR.Rubi
