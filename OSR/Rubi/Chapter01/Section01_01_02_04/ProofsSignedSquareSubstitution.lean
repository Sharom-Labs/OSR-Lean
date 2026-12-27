module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
public import OSR.Toolkit.SignedSquareSubstitution
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Square substitution with real exponents on both half-lines -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def signedSquareTwoQuadratics : Expr :=
  .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p"))

/-- RUBI 1.1.2.4 #23: substituting `y = x²` with the orientation restored on `x < 0`. -/
def rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitutionSignedSquare : CalculusRule :=
  { rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution with
    id := "integration.rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitutionSignedSquare"
    conditions := []
    result := .app2 .mul signedSquareFactor (.var "I1")
    integrals := [("I1", signedSquareResidual signedSquareTwoQuadratics)]
    description := "RUBI 1.1.2.4 #23, signed square substitution" }

def rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitutionSignedSquare.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitutionSignedSquare_holds_real :
    rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitutionSignedSquare.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitutionSignedSquare.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitutionSignedSquare.heads], fun E _ => ?_⟩
  refine real_signed_square_substitution E fun env v h => ?_
  simp only [rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitutionSignedSquare, rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution, signedSquareTwoQuadratics] at h ⊢
  read_rule at h ⊢
  simp only [realWithHeads_pow, pow_defined_iff_real] at h ⊢
  exact ⟨h.1.1, ⟨h.1.2, h.2⟩, mul_assoc _ _ _⟩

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
    let r := rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitutionSignedSquare
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧ evalWithPowers I P env r.body = 1 ∧
      evalWithPowers I P env signedSquareFactor = -(1 / 2) := by
  simp only [rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitutionSignedSquare, rubi01_01_02_04Rule004XPowerTimesTwoQuadraticBinomialPowersSubstitution, List.not_mem_nil, false_implies, implies_true, true_and, signedSquareFactor]
  read_rule
  norm_num [signedSquareSample, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
    realFunctionsOfHeads_fn_defined, withHeadInterpretation_abs, realWithHeads_pow, pow_defined_iff_real,
    RealPowerIsDefined, Real.rpow_neg_one]
  exact ⟨0, by norm_num⟩

end OSR.Rubi
