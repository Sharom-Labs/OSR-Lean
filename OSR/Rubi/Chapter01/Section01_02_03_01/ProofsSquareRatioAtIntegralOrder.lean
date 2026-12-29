module

public import OSR.Rubi.Chapter01.Section01_02_03_01.StatedLocallyConstantFactor
public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.PowerIdentities

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The double-root rewrite at an integral order does not need a cut of the linear factor. -/
def rubi01_02_03_01Version4_16Rule003TrinomialPowerRewritingAtIntegralOrder : CalculusRule :=
  { rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting with
    id := "integration.rubi01_02_03_01Version4_16Rule003TrinomialPowerRewritingAtIntegralOrder"
    conditions := .int (.var "p") :: rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting.conditions
    result := .app2 .mul (.pow (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))) (.var "p")) (.var "I1")
    offCutComplex := [] }

def rubi01_02_03_01Version4_16Rule003TrinomialPowerRewritingAtIntegralOrder.heads : List HeadSemantics := []

private theorem holds (E : HeadInterpretation ℂ) :
    let r := rubi01_02_03_01Version4_16Rule003TrinomialPowerRewritingAtIntegralOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient (by decide) ?_ ?_
  · intro env hc t hF
    let K := L.pow
    simp only [rubi01_02_03_01Version4_16Rule003TrinomialPowerRewritingAtIntegralOrder,
      rubi01_02_03_01Version4_16Rule003TrinomialPowerRewriting, AllConditionsHold, AllIntegrandsDefined, ConditionHolds, TermIsDefined,
      exprValue, Expr.closed, Function.update_self, Function.update_apply, String.reduceEq, ite_false,
      Int.cast_ofNat, Int.cast_zero, Int.cast_neg, Int.cast_one, Bool.false_eq_true, false_or, false_and, true_and,
      and_true, Bool.true_and, zpow_neg_one] at hc hF ⊢
    obtain ⟨⟨j, hj⟩, hn, hd, hc, -⟩ := hc
    have ht := hF.1.1
    have hp := L.pow_two_mul ht
    have c4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) hc
    rw [show env "n2" = 2 * env "n" from hn] at hF ⊢
    rw [hp] at hF ⊢
    have heq : (env "b" + 2 * env "c" * t ^ env "n") ^ (2 : ℕ) =
        (4 * env "c") * (env "a" + env "b" * t ^ env "n" + env "c" * (t ^ env "n" * t ^ env "n")) := by
      have hd := hd.2
      change env "b" ^ (2 : ℤ) + (-1 : ℂ) * 4 * env "a" * env "c" = 0 at hd
      rw [zpow_ofNat] at hd
      linear_combination hd
    have hu := K.ne_zero _ _ hF.2
    change env "a" + env "b" * t ^ env "n" + env "c" * (t ^ env "n") ^ (2 : ℕ) ≠ 0 at hu
    rw [pow_two] at hu
    have hw : env "b" + 2 * env "c" * t ^ env "n" ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at heq
      exact (mul_ne_zero c4 hu) heq.symm
    refine ⟨⟨ht, .inr ⟨hw, 2 * j, by rw [hj]; push_cast; ring⟩⟩,
      ⟨(fun _ => c4), .inr ⟨inv_ne_zero c4, j, hj⟩⟩, ?_⟩
    change ((4 * env "c")⁻¹) ^ (env "p" : ℂ) *
      (env "b" + 2 * env "c" * t ^ env "n") ^ (2 * env "p") =
        (env "a" + env "b" * t ^ env "n" + env "c" * (t ^ env "n") ^ (2 : ℕ)) ^ (env "p" : ℂ)
    rw [hj, show (2 : ℂ) * (j : ℂ) = ((2 * j : ℤ) : ℂ) by push_cast; ring,
      Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_intCast, zpow_mul, zpow_ofNat, heq, pow_two,
      mul_zpow, inv_zpow, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ c4), one_mul]
  · intro env _ t w _ _
    simp [exprValue]

theorem rubi01_02_03_01Version4_16Rule003TrinomialPowerRewritingAtIntegralOrder_holds_complex :
    rubi01_02_03_01Version4_16Rule003TrinomialPowerRewritingAtIntegralOrder.HoldsForAllExponentsWithHeads
      rubi01_02_03_01Version4_16Rule003TrinomialPowerRewritingAtIntegralOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => holds E⟩

end OSR.Rubi
