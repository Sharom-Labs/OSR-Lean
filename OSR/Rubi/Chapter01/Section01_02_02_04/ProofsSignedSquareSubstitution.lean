module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To022OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules105To109AndUnreleasedRules090To091AndVersion4_16Rules007To043OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
public import OSR.Toolkit.SignedSquareSubstitution
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Square substitution with real exponents on both half-lines -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def signedSquareScaledTrinomial : Expr :=
  .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))

/-- RUBI 1.2.2.4 #1: substituting `y = x²` with the orientation restored on `x < 0`. -/
def rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitutionSignedSquare : CalculusRule :=
  { rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution with
    id := "integration.rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitutionSignedSquare"
    conditions := []
    result := .app2 .mul signedSquareFactor (.var "I1")
    integrals := [("I1", signedSquareResidual signedSquareScaledTrinomial)]
    description := "RUBI 1.2.2.4 #1, signed square substitution" }

def rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitutionSignedSquare.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitutionSignedSquare_holds_real :
    rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitutionSignedSquare.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitutionSignedSquare.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitutionSignedSquare.heads], fun E _ => ?_⟩
  refine real_signed_square_substitution E fun env v h => ?_
  simp only [rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitutionSignedSquare, rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution, signedSquareScaledTrinomial] at h ⊢
  read_rule at h ⊢
  simp only [realWithHeads_pow, pow_defined_iff_real] at h ⊢
  have h4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  simp only [h4] at ⊢
  exact ⟨h.1.1, ⟨h.1.2, h.2⟩, mul_assoc _ _ _⟩

def signedSquareScaledBinomial : Expr :=
  .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))

/-- RUBI 1.2.2.4 #2: substituting `y = x²` with the orientation restored on `x < 0`. -/
def rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitutionSignedSquare : CalculusRule :=
  { rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution with
    id := "integration.rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitutionSignedSquare"
    conditions := []
    result := .app2 .mul signedSquareFactor (.var "I1")
    integrals := [("I1", signedSquareResidual signedSquareScaledBinomial)]
    description := "RUBI 1.2.2.4 #2, signed square substitution" }

def rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitutionSignedSquare.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitutionSignedSquare_holds_real :
    rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitutionSignedSquare.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitutionSignedSquare.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitutionSignedSquare.heads], fun E _ => ?_⟩
  refine real_signed_square_substitution E fun env v h => ?_
  simp only [rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitutionSignedSquare, rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution, signedSquareScaledBinomial] at h ⊢
  read_rule at h ⊢
  simp only [realWithHeads_pow, pow_defined_iff_real] at h ⊢
  have h4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  simp only [h4] at ⊢
  exact ⟨h.1.1, ⟨h.1.2, h.2⟩, mul_assoc _ _ _⟩

def signedSquareQuadraticAndQuartic : Expr :=
  .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))

/-- RUBI 1.2.2.4 #7: substituting `y = x²` with the orientation restored on `x < 0`. -/
def rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionSignedSquare : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution with
    id := "integration.rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionSignedSquare"
    conditions := []
    result := .app2 .mul signedSquareFactor (.var "I1")
    integrals := [("I1", signedSquareResidual signedSquareQuadraticAndQuartic)]
    description := "RUBI 1.2.2.4 #7, signed square substitution" }

def rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionSignedSquare.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionSignedSquare_holds_real :
    rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionSignedSquare.HoldsForAllExponentsWithHeads rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionSignedSquare.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionSignedSquare.heads], fun E _ => ?_⟩
  refine real_signed_square_substitution E fun env v h => ?_
  simp only [rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionSignedSquare, rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution, signedSquareQuadraticAndQuartic] at h ⊢
  read_rule at h ⊢
  simp only [realWithHeads_pow, pow_defined_iff_real] at h ⊢
  have h4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  simp only [h4] at ⊢
  exact ⟨h.1.1, ⟨h.1.2, h.2⟩, mul_assoc _ _ _⟩

private def signedSquareSample : String → ℝ
  | "p" | "q" | "m" => 0
  | "x" => -1
  | _ => 1

/-- With `x = -1` and `m = 0`, the body is 1 and the restored factor is `-1/2`.
The unsigned `1/2` chart gives the opposite orientation at this point. -/
private theorem signed_square_trinomial_applies_real :
    let E := realFunctionsOfHeads (fun _ _ => 1)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := signedSquareSample
    let r := rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitutionSignedSquare
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧ evalWithPowers I P env r.body = 1 ∧
      evalWithPowers I P env signedSquareFactor = -(1 / 2) := by
  simp only [rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitutionSignedSquare, rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution, List.not_mem_nil, false_implies, implies_true, true_and, signedSquareFactor]
  read_rule
  norm_num [signedSquareSample, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
    realFunctionsOfHeads_fn_defined, withHeadInterpretation_abs, realWithHeads_pow, pow_defined_iff_real,
    RealPowerIsDefined, Real.rpow_neg_one]
  exact ⟨0, by norm_num⟩

/-- With `x = -1` and `m = 0`, the body is 1 and the restored factor is `-1/2`.
The unsigned `1/2` chart gives the opposite orientation at this point. -/
private theorem signed_square_binomial_applies_real :
    let E := realFunctionsOfHeads (fun _ _ => 1)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := signedSquareSample
    let r := rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitutionSignedSquare
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧ evalWithPowers I P env r.body = 1 ∧
      evalWithPowers I P env signedSquareFactor = -(1 / 2) := by
  simp only [rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitutionSignedSquare, rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution, List.not_mem_nil, false_implies, implies_true, true_and, signedSquareFactor]
  read_rule
  norm_num [signedSquareSample, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
    realFunctionsOfHeads_fn_defined, withHeadInterpretation_abs, realWithHeads_pow, pow_defined_iff_real,
    RealPowerIsDefined, Real.rpow_neg_one]
  exact ⟨0, by norm_num⟩

/-- With `x = -1` and `m = 0`, the body is 1 and the restored factor is `-1/2`.
The unsigned `1/2` chart gives the opposite orientation at this point. -/
private theorem signed_square_two_factors_applies_real :
    let E := realFunctionsOfHeads (fun _ _ => 1)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := signedSquareSample
    let r := rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionSignedSquare
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧ evalWithPowers I P env r.body = 1 ∧
      evalWithPowers I P env signedSquareFactor = -(1 / 2) := by
  simp only [rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionSignedSquare, rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution, List.not_mem_nil, false_implies, implies_true, true_and, signedSquareFactor]
  read_rule
  norm_num [signedSquareSample, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
    realFunctionsOfHeads_fn_defined, withHeadInterpretation_abs, realWithHeads_pow, pow_defined_iff_real,
    RealPowerIsDefined, Real.rpow_neg_one]
  exact ⟨0, by norm_num⟩

end OSR.Rubi
