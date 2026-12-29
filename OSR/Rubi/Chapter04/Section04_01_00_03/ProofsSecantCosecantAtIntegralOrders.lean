module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_03.StatedRules001To014
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Integer secant and cosecant powers can be inverted on both sides of the cuts. -/
def rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAtIntegralOrders : CalculusRule :=
  { rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting with
    id := "integration.rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAtIntegralOrders"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m:14"
    result := .app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 2) (.var "m")))
      (.pow (.var "b") (.app2 .mul (.int 2) (.var "n")))) (.var "I1")
    conditions := .int (.var "m") :: .int (.var "n") :: rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting.conditions }

def rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAtIntegralOrders.heads : List HeadSemantics := []

private theorem sec_csc_integer_quotient (E : HeadInterpretation ℂ) :
    let r := rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAtIntegralOrders
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAtIntegralOrders,
      rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting] at hc hF ⊢
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, ha, _, _, hb, _⟩ := hc
    have hc0 := L.fn.sec_ne _ hF.1.1
    have hs0 := L.fn.csc_ne _ hF.2.1
    simp only [L.fn.sec_eq, L.fn.csc_eq] at ⊢
    rw [hm, hn]
    have negCast (k : ℤ) : -1 * (k : ℂ) = ((-k : ℤ) : ℂ) := by push_cast; ring
    have twiceCast (k : ℤ) : 2 * (k : ℂ) = ((2*k : ℤ) : ℂ) := by push_cast; rfl
    rw [negCast m, negCast n, twiceCast m, twiceCast n]
    refine ⟨⟨L.pow.int_defined _ (-m) (mul_ne_zero ha hc0),
      L.pow.int_defined _ (-n) (mul_ne_zero hb hs0)⟩,
      ⟨L.pow.int_defined _ (2*m) ha, L.pow.int_defined _ (2*n) hb⟩, ?_⟩
    simp only [L.pow.pow_int, mul_zpow, inv_zpow, zpow_neg, two_mul, zpow_add₀ ha, zpow_add₀ hb]
    field_simp [zpow_ne_zero m ha, zpow_ne_zero n hb]
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAtIntegralOrders_holds_complex :
    rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAtIntegralOrders.HoldsForAllExponentsWithHeads
      rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAtIntegralOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => sec_csc_integer_quotient E⟩

end OSR.Rubi
