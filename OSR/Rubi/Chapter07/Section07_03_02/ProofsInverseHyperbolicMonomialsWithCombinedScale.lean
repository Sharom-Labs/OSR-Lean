module

public import OSR.Rubi.Chapter07.Section07_03_02.ProofsRealCoordinateScaleSplit
public import OSR.Toolkit.CombinedScale

@[expose] public section

/-! Extract the real monomial scale without using a split order. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Keep the inverse hyperbolic weight as written and extract the full scale `d^m`. -/
def rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithCombinedScale : CalculusRule := { rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting with
  id := "integration.rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithCombinedScale"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:17"
  offCutComplex := []
  result := .app2 .mul (combinedScaleCoefficient "d") (.var "I1")
  integrals := [("I1", .app2 .mul combinedScaleResidual (inverseHyperbolicScaleWeight false))]
  conditions := [combinedScaleCondition "d"] }

def rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithCombinedScale.heads : List HeadSemantics := []

theorem rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithCombinedScale_holds_real :
    rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithCombinedScale.HoldsForAllExponentsWithHeads rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithCombinedScale.heads .real :=
  ⟨by simp [rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingWithCombinedScale.heads, AllHeadsHaveMeaning], fun E _ =>
    real_combined_scale E "d" (by decide) (by decide) (factorsOfProduct (inverseHyperbolicScaleWeight false))
      (List.Perm.refl _) (List.Perm.refl _)⟩

/-- Keep the inverse hyperbolic weight as written and extract the full scale `d^m`. -/
def rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithCombinedScale : CalculusRule := { rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting with
  id := "integration.rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithCombinedScale"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:18"
  offCutComplex := []
  result := .app2 .mul (combinedScaleCoefficient "d") (.var "I1")
  integrals := [("I1", .app2 .mul combinedScaleResidual (inverseHyperbolicScaleWeight true))]
  conditions := [combinedScaleCondition "d"] }

def rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithCombinedScale.heads : List HeadSemantics := []

theorem rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithCombinedScale_holds_real :
    rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithCombinedScale.HoldsForAllExponentsWithHeads rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithCombinedScale.heads .real :=
  ⟨by simp [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingWithCombinedScale.heads, AllHeadsHaveMeaning], fun E _ =>
    real_combined_scale E "d" (by decide) (by decide) (factorsOfProduct (inverseHyperbolicScaleWeight true))
      (List.Perm.refl _) (List.Perm.refl _)⟩

end OSR.Rubi
