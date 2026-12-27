module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_06.StatedRules001To007AndUnreleasedRules007To009AndVersion4_16Rule003
public import OSR.Toolkit.SignedSquareSubstitution
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Square substitution with real exponents on both half-lines -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def signedSquarePolynomialAndQuartic : Expr :=
  .app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))

/-- RUBI 1.2.2.6 #1: substituting `y = x²` with the orientation restored on `x < 0`. -/
def rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionSignedSquare : CalculusRule :=
  { rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution with
    id := "integration.rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionSignedSquare"
    conditions := []
    result := .app2 .mul signedSquareFactor (.var "I1")
    integrals := [("I1", signedSquareResidual signedSquarePolynomialAndQuartic)]
    description := "RUBI 1.2.2.6 #1, signed square substitution" }

def rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionSignedSquare.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionSignedSquare_holds_real :
    rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionSignedSquare.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionSignedSquare.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionSignedSquare.heads], fun E _ => ?_⟩
  refine real_signed_square_substitution E fun env v h => ?_
  simp only [rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionSignedSquare, rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution, signedSquarePolynomialAndQuartic] at h ⊢
  read_rule at h ⊢
  simp only [realWithHeads_pow, pow_defined_iff_real, Real.rpow_two] at h ⊢
  have h4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  simp only [h4] at ⊢
  exact ⟨h.1.1, ⟨h.1.2.2, h.2⟩, mul_assoc _ _ _⟩

private def signedSquareSample : String → ℝ
  | "p" | "q" | "m" => 0
  | "x" => -1
  | _ => 1

/-- With `x = -1` and `m = 0`, the body is 1 and the restored factor is `-1/2`.
The unsigned `1/2` chart gives the opposite orientation at this point. -/
private theorem signed_square_even_exponent_applies_real :
    let E := realFunctionsOfHeads (fun _ _ => 1)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := signedSquareSample
    let r := rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionSignedSquare
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧ evalWithPowers I P env r.body = 1 ∧
      evalWithPowers I P env signedSquareFactor = -(1 / 2) := by
  simp only [rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitutionSignedSquare, rubi01_02_02_06Rule002XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerSubstitution, List.not_mem_nil, false_implies, implies_true, true_and, signedSquareFactor]
  read_rule
  norm_num [signedSquareSample, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
    realFunctionsOfHeads_fn_defined, withHeadInterpretation_abs, realWithHeads_pow, pow_defined_iff_real,
    RealPowerIsDefined, Real.rpow_neg_one]
  exact ⟨0, by norm_num⟩

end OSR.Rubi
