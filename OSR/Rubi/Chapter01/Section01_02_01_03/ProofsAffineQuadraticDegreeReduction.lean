module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules063To092WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.AffineQuadraticDegree
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Degree reduction for two affine powers times a quadratic power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.AffineQuadraticDegree

/-- Differentiate `x` times the integrand. Subtracting the leading-degree contribution lowers
at least one exponent in each summand of the residual. -/
def rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree : CalculusRule where
  id := "integration.rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:90"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction.body
  result := result false
  integrals := [("I1", residual false)]
  independent := rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction.independent
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction.priority
  description := "RUBI 1.2.1.3 #90: reduction by degree without an integer test"
  provenance := rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction.provenance

theorem rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree_holds_real :
    rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.HoldsForAllExponents .real :=
  holds InterpretationLaws.real false

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else if k = "b" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree, rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree_holds_complex :
    rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  holds InterpretationLaws.complex false

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else if k = "b" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree, rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]


/-- Differentiate `x` times the integrand. Subtracting the leading-degree contribution lowers
at least one exponent in each summand of the residual. -/
def rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree : CalculusRule where
  id := "integration.rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:147"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.body
  result := result false
  integrals := [("I1", residual false)]
  independent := rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.independent
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.priority
  description := "RUBI 1.2.1.3 #147: reduction by degree without an integer test"
  provenance := rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.provenance

theorem rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree_holds_real :
    rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.HoldsForAllExponents .real :=
  holds InterpretationLaws.real false

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else if k = "b" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree, rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree_holds_complex :
    rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  holds InterpretationLaws.complex false

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else if k = "b" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree, rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

end OSR.Rubi
