module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules094To109OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Toolkit.AffineQuadraticDegree
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Degree reduction without integer exponent tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.AffineQuadraticDegree

/-- Subtract the derivative contribution of `x` times the original integrand. -/
def rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReductionByDegree : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReductionByDegree"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:96"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction.body
  result := result false
  integrals := [("I1", residual false)]
  independent := rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction.independent
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction.priority
  description := "RUBI 1.2.1.4 #96: reduction by degree without an integer test"
  provenance := rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction.provenance

theorem rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReductionByDegree_holds_real :
    rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReductionByDegree.HoldsForAllExponents .real := holds InterpretationLaws.real false

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReductionByDegree.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReductionByDegree, rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReductionByDegree_holds_complex :
    rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReductionByDegree.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| holds InterpretationLaws.complex false

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReductionByDegree.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReductionByDegree, rubi01_02_01_04Version4_16Rule096TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

/-- Subtract the derivative contribution of `x` times the original integrand. -/
def rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:97"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction.body
  result := result true
  integrals := [("I1", residual true)]
  independent := rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction.independent
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction.priority
  description := "RUBI 1.2.1.4 #97: reduction by degree without an integer test"
  provenance := rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction.provenance

theorem rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree_holds_real :
    rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.HoldsForAllExponents .real := holds InterpretationLaws.real true

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree, rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree_holds_complex :
    rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| holds InterpretationLaws.complex true

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree, rubi01_02_01_04Version4_16Rule097TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

end OSR.Rubi
