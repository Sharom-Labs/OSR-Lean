module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- An integral outer order distributes across the four factors without new cuts. -/
def rubi01_01_01_04Rule046FourLinearPowersPowerRewritingAtIntegralOrder : CalculusRule :=
  { rubi01_01_01_04Rule046FourLinearPowersPowerRewriting with
    id := "integration.rubi01_01_01_04Rule046FourLinearPowersPowerRewritingAtIntegralOrder"
    result := .app2 .mul (.pow (.var "i") (.var "r")) (.var "I1")
    offCutComplex := []
    conditions := .int (.var "r") :: rubi01_01_01_04Rule046FourLinearPowersPowerRewriting.conditions }

def rubi01_01_01_04Rule046FourLinearPowersPowerRewritingAtIntegralOrder.heads : List HeadSemantics := []

private theorem four_affine_powers_hold (E : HeadInterpretation ℂ) :
    let r := rubi01_01_01_04Rule046FourLinearPowersPowerRewritingAtIntegralOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi01_01_01_04Rule046FourLinearPowersPowerRewritingAtIntegralOrder,
      rubi01_01_01_04Rule046FourLinearPowersPowerRewriting, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi01_01_01_04Rule046FourLinearPowersPowerRewriting] at hc hF ⊢
    obtain ⟨⟨r, hr⟩, _⟩ := hc
    obtain ⟨⟨⟨dA, dC⟩, dE⟩, dG⟩ := hF.1
    have hi : env "i" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.2 (by simp [h])
    have hA := L.alg.mul_int _ _ r dA
    have hC := L.alg.mul_int _ _ r dC
    have hE := L.alg.mul_int _ _ r dE
    have hG := L.alg.mul_int _ _ r dG
    simp only [hr]
    refine ⟨⟨⟨⟨hA.1, hC.1⟩, hE.1⟩, hG.1⟩, L.pow.int_defined _ _ hi, ?_⟩
    rw [hA.2, hC.2, hE.2, hG.2]
    simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_zpow]
    ring
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi01_01_01_04Rule046FourLinearPowersPowerRewritingAtIntegralOrder_holds_complex :
    rubi01_01_01_04Rule046FourLinearPowersPowerRewritingAtIntegralOrder.HoldsForAllExponentsWithHeads
      rubi01_01_01_04Rule046FourLinearPowersPowerRewritingAtIntegralOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => four_affine_powers_hold E⟩

end OSR.Rubi
