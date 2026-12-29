module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_02.StatedOffCutFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The scaled reciprocal factors multiply to a constant at integral first order. -/
def rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAtIntegralOrder : CalculusRule :=
  { rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAtIntegralOrder"
    result := .app2 .mul (.pow (.app2 .mul (.var "c") (.var "d")) (.var "m")) (.var "I1")
    offCutComplex := []
    conditions := .int (.var "m") :: rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts.conditions }

def rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAtIntegralOrder.heads : List HeadSemantics := []

private theorem reciprocal_trig_integral (E : HeadInterpretation ℂ) :
    let r := rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAtIntegralOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    simp only [rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAtIntegralOrder, rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts, AllIntegrandsDefined] at hc hF ⊢
    slope_values [rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts] at hc hF ⊢
    obtain ⟨⟨m, hm⟩, -, hd⟩ := hc
    generalize env "a" + env "b" * t = z at hF ⊢
    have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hF.1.2.2 (by simp [h])
    have s0 := L.fn.cot_ne _ hF.1.2.1
    have c0 := L.fn.tan_ne _ hF.2.1
    have pair : (FieldInterpretation.complex.withHeadInterpretation E).fn .cot z *
        (FieldInterpretation.complex.withHeadInterpretation E).tan z = 1 := by
      rw [L.fn.cot_eq, L.fn.tan_eq]
      field_simp
    have hshift : env "n" + -1 * (m : ℂ) = env "n" + ((-m : ℤ) : ℂ) := by push_cast; ring
    rw [hm, hshift]
    refine ⟨⟨hF.1.1, hF.2.1, L.pow.shift_defined _ _ (-m) hF.2.2⟩,
      L.pow.int_defined _ m (mul_ne_zero hc0 hd), ?_⟩
    rw [L.pow.pow_add_int _ _ _ (L.pow.ne_zero _ _ hF.2.2)]
    simp only [L.pow.pow_int, zpow_neg]
    have X0 := L.pow.ne_zero _ _ hF.2.2
    have eqprod : ∀ (c d u v : ℂ), u * v = 1 → (c * u) * (d * v) = c * d := by
      intro c d u v huv
      calc
        (c * u) * (d * v) = (c * d) * (u * v) := by ring
        _ = c * d := by rw [huv, mul_one]
    rw [← eqprod (env "c") (env "d") _ _ pair, mul_zpow]
    field_simp [zpow_ne_zero _ X0]
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAtIntegralOrder_holds_complex :
    rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAtIntegralOrder.HoldsForAllExponentsWithHeads rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAtIntegralOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => reciprocal_trig_integral E⟩

end OSR.Rubi
