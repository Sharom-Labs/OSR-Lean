module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_02.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Integral orders of the two scaled powers remove the cut at `x`, without changing the logarithm. -/
def rubi03_01_02Rule012TwoXPowersTimesPowerOfLinearInLogOfXPowerRewritingAtIntegralOrders : CalculusRule :=
  { rubi03_01_02Rule012TwoXPowersTimesPowerOfLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_02Rule012TwoXPowersTimesPowerOfLinearInLogOfXPowerRewritingAtIntegralOrders"
    legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:12"
    result := .app2 .mul (.app2 .mul (.pow (.var "d1") (.var "m1")) (.pow (.var "d2") (.var "m2"))) (.var "I1")
    offCutComplex := []
    conditions := [.int (.var "m1"), .int (.var "m2")] }

def rubi03_01_02Rule012TwoXPowersTimesPowerOfLinearInLogOfXPowerRewritingAtIntegralOrders.heads : List HeadSemantics := []

private theorem two_logarithmic_monomials_hold (E : HeadInterpretation ℂ) :
    let r := rubi03_01_02Rule012TwoXPowersTimesPowerOfLinearInLogOfXPowerRewritingAtIntegralOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi03_01_02Rule012TwoXPowersTimesPowerOfLinearInLogOfXPowerRewritingAtIntegralOrders,
      rubi03_01_02Rule012TwoXPowersTimesPowerOfLinearInLogOfXPowerRewriting, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi03_01_02Rule012TwoXPowersTimesPowerOfLinearInLogOfXPowerRewriting] at hc hF ⊢
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hc
    have h1 : env "d1" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.1.1.2 (by simp [h])
    have h2 : env "d2" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.1.2.2 (by simp [h])
    have X₁ := L.alg.mul_int t (env "q1") m hF.1.1.1
    have X₂ := L.alg.mul_int t (env "q2") n hF.1.2.1
    have hsum := L.alg.add _ _ _ X₁.1 X₂.1
    rw [hm, hn, mul_comm (m : ℂ), mul_comm (n : ℂ)]
    refine ⟨⟨hsum.1, hF.2⟩, ⟨L.pow.int_defined _ m h1, L.pow.int_defined _ n h2⟩, ?_⟩
    rw [hsum.2, X₁.2, X₂.2]
    simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_zpow]
    ring
  · intro env _ t w _ _
    simp [exprValue]

/-- The printed monomial ratio is constant for integer outer powers, on either side of the old cut. -/
theorem rubi03_01_02Rule012TwoXPowersTimesPowerOfLinearInLogOfXPowerRewritingAtIntegralOrders_holds_complex :
    rubi03_01_02Rule012TwoXPowersTimesPowerOfLinearInLogOfXPowerRewritingAtIntegralOrders.HoldsForAllExponentsWithHeads
      rubi03_01_02Rule012TwoXPowersTimesPowerOfLinearInLogOfXPowerRewritingAtIntegralOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => two_logarithmic_monomials_hold E⟩

end OSR.Rubi
