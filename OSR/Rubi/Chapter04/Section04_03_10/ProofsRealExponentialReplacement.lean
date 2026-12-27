module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.ProofsRealDoubleAngle
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules001To024AndUnreleasedRule027
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # A real replacement for the exponential form of an affine tangent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Replace the complex-only exponential reciprocal by the real half-angle quotient. -/
def rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewritingRealAngle : CalculusRule :=
  { rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting with
    id := "integration.rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewritingRealAngle"
    integrals := rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewritingDoubleAngleReal.integrals
    description := "Real half-angle quotient in place of the complex exponential reciprocal"
    conditions := [] }

def rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewritingRealAngle.heads : List HeadSemantics := []

theorem rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewritingRealAngle_holds_real :
    rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewritingRealAngle.HoldsForAllExponentsWithHeads
      rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewritingRealAngle.heads .real :=
  rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewritingDoubleAngleReal_holds_real

private theorem exponential_replacement_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" then -1 else if s = "n" then -1 else 1
    let r := rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewritingRealAngle
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  norm_num [rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewritingRealAngle,
    rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, RealPowerIsDefined]

/-- Replace the complex-only exponential reciprocal by the real half-angle quotient. -/
def rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingRealAngle : CalculusRule :=
  { rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting with
    id := "integration.rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingRealAngle"
    integrals := rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewritingDoubleAngleReal.integrals
    description := "Real half-angle quotient in place of the complex exponential reciprocal"
    conditions := [] }

def rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingRealAngle.heads : List HeadSemantics := []

theorem rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingRealAngle_holds_real :
    rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingRealAngle.HoldsForAllExponentsWithHeads
      rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingRealAngle.heads .real :=
  rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewritingDoubleAngleReal_holds_real

private theorem nonisotropic_exponential_replacement_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" then -1 else if s = "n" then -1 else 1
    let r := rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingRealAngle
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  norm_num [rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingRealAngle,
    rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, RealPowerIsDefined]

end OSR.Rubi
