module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules066To090WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
public import OSR.Toolkit.AffineQuadraticDegree
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Degree reduction without integer exponent tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.AffineQuadraticDegree

/-- Subtract the derivative contribution of `x` times the original integrand. -/
def rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree : CalculusRule where
  id := "integration.rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:95"
  shape := .antiderivRec; x := "x"
  body := rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction.body
  result := result true
  integrals := [("I1", residual true)]
  independent := rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction.independent
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction.priority
  description := "RUBI 1.1.2.9 #95: reduction by degree without an integer test"
  provenance := rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction.provenance

theorem rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree_holds_real :
    rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.HoldsForAllExponents .real := holds InterpretationLaws.real true

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.body := by
  norm_num [rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree, rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree_holds_complex :
    rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| holds InterpretationLaws.complex true

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.body := by
  norm_num [rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree, rubi01_01_02_09Rule013TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

/-- Subtract the derivative contribution of `x` times the original integrand. -/
def rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree : CalculusRule where
  id := "integration.rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:148"
  shape := .antiderivRec; x := "x"
  body := rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReduction.body
  result := result true
  integrals := [("I1", residual true)]
  independent := rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReduction.independent
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReduction.priority
  description := "RUBI 1.1.2.9 #148: reduction by degree without an integer test"
  provenance := rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReduction.provenance

theorem rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree_holds_real :
    rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.HoldsForAllExponents .real := holds InterpretationLaws.real true

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else if k = "a" then -1 else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.body := by
  norm_num [rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree, rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree_holds_complex :
    rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| holds InterpretationLaws.complex true

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else if k = "a" then -1 else if k = "x" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.body := by
  norm_num [rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree, rubi01_01_02_09Rule079TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

/-- Subtract the derivative contribution of `x` times the original integrand. -/
def rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree : CalculusRule where
  id := "integration.rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:153"
  shape := .antiderivRec; x := "x"
  body := rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReduction.body
  result := result true
  integrals := [("I1", residual true)]
  independent := rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReduction.independent
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReduction.priority
  description := "RUBI 1.1.2.9 #153: reduction by degree without an integer test"
  provenance := rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReduction.provenance

theorem rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree_holds_real :
    rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.HoldsForAllExponents .real := holds InterpretationLaws.real true

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.body := by
  norm_num [rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree, rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree_holds_complex :
    rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| holds InterpretationLaws.complex true

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.body := by
  norm_num [rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree, rubi01_01_02_09Rule084TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

/-- Subtract the derivative contribution of `x` times the original integrand. -/
def rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree : CalculusRule where
  id := "integration.rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:179"
  shape := .antiderivRec; x := "x"
  body := rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReduction.body
  result := result true
  integrals := [("I1", residual true)]
  independent := rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReduction.independent
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReduction.priority
  description := "RUBI 1.1.2.9 #179: reduction by degree without an integer test"
  provenance := rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReduction.provenance

theorem rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree_holds_real :
    rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.HoldsForAllExponents .real := holds InterpretationLaws.real true

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.body := by
  norm_num [rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree, rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree_holds_complex :
    rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| holds InterpretationLaws.complex true

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree.body := by
  norm_num [rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReductionByDegree, rubi01_01_02_09Rule114TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

end OSR.Rubi
