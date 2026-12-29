module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
public import OSR.Toolkit.CombinedScale

@[expose] public section

/-! Use the combined coefficient `f^m` without imposing relations on the other orders. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev integralScaleProduct (U A B : Expr) : Expr := .app2 .mul (.app2 .mul U A) B

private theorem combined_scale (E : HeadInterpretation ℝ) (A B : Expr) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" [combinedScaleCondition "f"]
      (integralScaleProduct (combinedScaleSource "f") A B)
      (.app2 .mul (combinedScaleCoefficient "f") (.var "I1"))
      [("I1", integralScaleProduct combinedScaleResidual A B)] :=
  real_combined_scale E "f" (by decide) (by decide) (factorsOfProduct A ++ factorsOfProduct B)
    (by simp [integralScaleProduct, factorsOfProduct, List.append_assoc])
    (by simp [integralScaleProduct, factorsOfProduct, List.append_assoc])

/-- Write the scale as `f^m` and leave both other factors unchanged. -/
def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingWithCombinedScale : CalculusRule := { rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingWithCombinedScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:5"
  result := .app2 .mul (combinedScaleCoefficient "f") (.var "I1")
  integrals := [("I1", integralScaleProduct combinedScaleResidual (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))]
  offCutComplex := []
  conditions := [combinedScaleCondition "f"] }

def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingWithCombinedScale.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingWithCombinedScale_holds_real :
    rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingWithCombinedScale.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingWithCombinedScale.heads .real :=
  ⟨by simp [rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingWithCombinedScale.heads, AllHeadsHaveMeaning], fun E _ => combined_scale E _ _⟩

/-- Write the scale as `f^m` and leave both other factors unchanged. -/
def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingWithCombinedScale : CalculusRule := { rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting with
  id := "integration.rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingWithCombinedScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:6"
  result := .app2 .mul (combinedScaleCoefficient "f") (.var "I1")
  integrals := [("I1", integralScaleProduct combinedScaleResidual (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))]
  offCutComplex := []
  conditions := [combinedScaleCondition "f"] }

def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingWithCombinedScale.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingWithCombinedScale_holds_real :
    rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingWithCombinedScale.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingWithCombinedScale.heads .real :=
  ⟨by simp [rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingWithCombinedScale.heads, AllHeadsHaveMeaning], fun E _ => combined_scale E _ _⟩

/-- Write the scale as `f^m` and leave both other factors unchanged. -/
def rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingWithCombinedScale : CalculusRule := { rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingWithCombinedScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:99"
  result := .app2 .mul (combinedScaleCoefficient "f") (.var "I1")
  integrals := [("I1", integralScaleProduct combinedScaleResidual (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "mn")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))]
  offCutComplex := []
  conditions := [combinedScaleCondition "f"] }

def rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingWithCombinedScale_holds_real :
    rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.heads .real :=
  ⟨by simp [rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.heads, AllHeadsHaveMeaning], fun E _ => combined_scale E _ _⟩

/-- Write the scale as `f^m` and leave both other factors unchanged. -/
def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingWithCombinedScale : CalculusRule := { rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingWithCombinedScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:102"
  result := .app2 .mul (combinedScaleCoefficient "f") (.var "I1")
  integrals := [("I1", integralScaleProduct combinedScaleResidual (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "mn")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "p")))]
  offCutComplex := []
  conditions := [combinedScaleCondition "f"] }

def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingWithCombinedScale.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingWithCombinedScale_holds_real :
    rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingWithCombinedScale.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingWithCombinedScale.heads .real :=
  ⟨by simp [rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingWithCombinedScale.heads, AllHeadsHaveMeaning], fun E _ => combined_scale E _ _⟩

/-- Write the scale as `f^m` and leave both other factors unchanged. -/
def rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithCombinedScale : CalculusRule := { rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithCombinedScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:80"
  result := .app2 .mul (combinedScaleCoefficient "f") (.var "I1")
  integrals := [("I1", integralScaleProduct combinedScaleResidual (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))]
  offCutComplex := []
  conditions := [combinedScaleCondition "f"] }

def rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.heads : List HeadSemantics := []

theorem rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithCombinedScale_holds_real :
    rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.heads .real :=
  ⟨by simp [rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.heads, AllHeadsHaveMeaning], fun E _ => combined_scale E _ _⟩

end OSR.Rubi
