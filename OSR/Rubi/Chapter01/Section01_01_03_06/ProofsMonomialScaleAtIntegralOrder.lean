module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules003To036
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The printed split monomial factor is constant at integral order, even off the positive chart. -/
def rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAtIntegralScaleOrder : CalculusRule :=
  { rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting with
    id := "integration.rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAtIntegralScaleOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:32"
    result := .app2 .mul (.pow (.var "g") (.var "m")) (.var "I1")
    offCutComplex := []
    conditions := [.int (.var "m"), .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))] }

def rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAtIntegralScaleOrder.heads : List HeadSemantics := []

private theorem integral_monomial_scale (E : HeadInterpretation ℂ) :
    let r := rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAtIntegralScaleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAtIntegralScaleOrder, rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting] at hc hF ⊢
    obtain ⟨⟨m, hm⟩, hmn⟩ := hc
    rw [hmn] at hF
    have hn := L.pow.ne_zero _ _ hF.1.1.1
    have he : env "g" ≠ 0 := fun h => hn (by simp [h])
    have ht : t ≠ 0 := fun h => hn (by simp [h])
    have dX := L.pow.int_defined t m ht
    rw [hmn, hm]
    refine ⟨⟨⟨⟨dX, hF.1.1.2⟩, hF.1.2⟩, hF.2⟩, L.pow.int_defined _ m he, ?_⟩
    simp only [L.pow.pow_int, mul_zpow]
    ring
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAtIntegralScaleOrder_holds_complex :
    rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAtIntegralScaleOrder.HoldsForAllExponentsWithHeads
      rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAtIntegralScaleOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => integral_monomial_scale E⟩

end OSR.Rubi
