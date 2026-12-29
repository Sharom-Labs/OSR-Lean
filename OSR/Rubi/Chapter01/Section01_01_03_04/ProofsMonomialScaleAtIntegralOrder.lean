module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The printed split monomial factor is constant at integral order, even off the positive chart. -/
def rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAtIntegralScaleOrder : CalculusRule :=
  { rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAtIntegralScaleOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:71"
    result := .app2 .mul (.pow (.var "e") (.var "m")) (.var "I1")
    offCutComplex := []
    conditions := [.int (.var "m"), .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))] }

def rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAtIntegralScaleOrder.heads : List HeadSemantics := []

private theorem integral_monomial_scale (E : HeadInterpretation ℂ) :
    let r := rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAtIntegralScaleOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAtIntegralScaleOrder, rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting] at hc hF ⊢
    obtain ⟨⟨m, hm⟩, hmn⟩ := hc
    rw [hmn] at hF
    have hn := L.pow.ne_zero _ _ hF.1.1
    have he : env "e" ≠ 0 := fun h => hn (by simp [h])
    have ht : t ≠ 0 := fun h => hn (by simp [h])
    have dX := L.pow.int_defined t m ht
    rw [hmn, hm]
    refine ⟨⟨⟨dX, hF.1.2⟩, hF.2⟩, L.pow.int_defined _ m he, ?_⟩
    simp only [L.pow.pow_int, mul_zpow]
    ring
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAtIntegralScaleOrder_holds_complex :
    rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAtIntegralScaleOrder.HoldsForAllExponentsWithHeads
      rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAtIntegralScaleOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => integral_monomial_scale E⟩

end OSR.Rubi
