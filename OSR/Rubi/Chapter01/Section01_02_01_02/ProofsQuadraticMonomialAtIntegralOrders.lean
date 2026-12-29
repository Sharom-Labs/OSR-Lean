module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- When both orders are integral, the quadratic can be split without a cut on either factor. -/
def rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewritingAtIntegralOrders : CalculusRule :=
  { rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting with
    id := "integration.rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewritingAtIntegralOrders"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:41"
    result := .app2 .mul (.pow (.var "e") (.var "m")) (.var "I1")
    offCutComplex := []
    conditions := .int (.var "m") :: .int (.var "p") :: rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting.conditions }

def rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewritingAtIntegralOrders.heads : List HeadSemantics := []

private theorem quadratic_monomial_hold (E : HeadInterpretation ℂ) :
    let r := rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewritingAtIntegralOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewritingAtIntegralOrders,
      rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewriting] at hc hF ⊢
    obtain ⟨⟨m, hm⟩, ⟨p, hp⟩, _⟩ := hc
    have hS := L.pow.ne_zero _ _ hF.1
    have ht : t ≠ 0 := fun h => hS (by simp [h])
    have he : env "e" ≠ 0 := fun h => hS (by simp [h])
    have hquad : env "b" * t + env "c" * t ^ 2 = t * (env "b" + env "c" * t) := by ring
    have hlin : env "b" + env "c" * t ≠ 0 := fun h => L.pow.ne_zero _ _ hF.2 (by rw [hquad, h, mul_zero])
    rw [hm, hp, hquad, ← Int.cast_add]
    refine ⟨⟨L.pow.int_defined _ (m+p) ht, L.pow.int_defined _ p hlin⟩, L.pow.int_defined _ m he, ?_⟩
    simp only [L.pow.pow_int, mul_zpow, zpow_add₀ ht]
    ring
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewritingAtIntegralOrders_holds_complex :
    rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewritingAtIntegralOrders.HoldsForAllExponentsWithHeads
      rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewritingAtIntegralOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => quadratic_monomial_hold E⟩

end OSR.Rubi
