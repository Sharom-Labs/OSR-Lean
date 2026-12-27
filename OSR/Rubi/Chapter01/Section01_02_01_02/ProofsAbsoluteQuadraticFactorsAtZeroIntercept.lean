module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsAbsoluteQuadraticFactors
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules004To026WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Real factorizations with a vanishing constant term in the linear factor -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private noncomputable def sample (k : String) : ℝ :=
  if k = "a" || k = "d" then 0 else if k = "m" || k = "p" then 1 / 2 else 1

/-- Keep the original sign in the locally constant quotient; the factorization does not divide by `d`. -/
def rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors : CalculusRule := { rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:1"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting.body (quadraticAbsoluteResidual false false)) (.var "I1")
  integrals := [("I1", quadraticAbsoluteResidual false false)]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0)] }

def rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.heads rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors .real := .of_off_all_cuts_real <|
  absoluteReduction_holds rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting false false rfl rfl rfl rfl rfl

example : (∀ c ∈ rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.conditions,
    ConditionHoldsWithPowers .real .real sample c) ∧
    DefinedWithPowers .real .real sample rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.body := by
  norm_num [sample, rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors, rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_natCast]

/-- Keep the original sign in the locally constant quotient; the factorization does not divide by `d`. -/
def rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingAbsoluteFactors : CalculusRule := { rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingAbsoluteFactors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:5"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting.body (quadraticAbsoluteResidual false true)) (.var "I1")
  integrals := [("I1", quadraticAbsoluteResidual false true)]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0)] }

def rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingAbsoluteFactors.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingAbsoluteFactors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingAbsoluteFactors.heads rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingAbsoluteFactors .real := .of_off_all_cuts_real <|
  absoluteReduction_holds rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting false true rfl rfl rfl rfl rfl

example : (∀ c ∈ rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingAbsoluteFactors.conditions,
    ConditionHoldsWithPowers .real .real sample c) ∧
    DefinedWithPowers .real .real sample rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingAbsoluteFactors.body := by
  norm_num [sample, rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingAbsoluteFactors, rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_natCast]

end OSR.Rubi
