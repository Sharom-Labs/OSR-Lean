module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedRules005To030AndVersion4_16Rule008
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Combining opposite binomial powers over ℝ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

private theorem opposite_real_product (a1 a2 b1 b2 : ℝ) {x n : ℝ}
    (he : a2 * b1 + a1 * b2 = 0) (hX : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) :
    a1 * a2 + b1 * b2 * x ^ (2 * n) = (a1 + b1 * x ^ n) * (a2 + b2 * x ^ n) := by
  have hs := (rpow_mul_of_defined hX 2).2
  norm_num only [Int.cast_ofNat, zpow_ofNat] at hs
  rw [hs]
  linear_combination -(x ^ n) * he

/-- The product is controlled by the two source powers, without coefficient sign tests. -/
def rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealProduct : CalculusRule :=
  { rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealProduct"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:16"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)] }

noncomputable def rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealProduct.heads : List HeadSemantics := rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads

theorem rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealProduct_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealProduct.heads
      rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealProduct .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealProduct.heads, rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads,
    Heads.isPolynomial], fun E _ => ?_⟩
  refine (InterpretationLawsNearPoint.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  slope_values [rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealProduct] at hc hF ⊢
  slope_values [rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, assignmentWithIntegrals, and_true, ite_true, ite_false,
    String.reduceEq] at ⊢
  slope_values [rubi01_01_03_08Rule030XPowerTimesPolynomialTimesTwoBinomialPowersRewriting]
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2,
    env "n" = n, env "p" = p at *
  simp only [realWithHeads_pow_defined_iff, realWithHeads_pow_eq] at hF ⊢
  obtain ⟨⟨⟨hXm, hFq⟩, hX, hU⟩, -, hV⟩ := hF
  have eqP := opposite_real_product a1 a2 b1 b2 hc hX
  obtain ⟨hP, eP⟩ := RealRule.mul_rpow (p := p) (u := a1 + b1 * x ^ n) (v := a2 + b2 * x ^ n) hU hV
  have hN := (rpow_mul_of_defined hX 2).1
  rw [eqP, eP]
  exact ⟨⟨⟨hXm, hFq⟩, hN, hP⟩, by ring⟩

/-- The product is controlled by the two source powers, without coefficient sign tests. -/
def rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealSplit : CalculusRule :=
  { rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealSplit"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:17"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
      .defined (.fn "k" (.args [(.var "p")])), .nint (.var "p")] }

noncomputable def rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealSplit.heads : List HeadSemantics := rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads

theorem rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealSplit_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealSplit.heads
      rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealSplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealSplit.heads, rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads,
    Heads.isPolynomial], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingAtDefinedRealSplit] at hc ⊢
  slope_values [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting] at hc ⊢
  obtain ⟨he, hk, hp⟩ := hc
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, evalWithPowers, true_and] at hk
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2,
    env "n" = n, env "p" = p at *
  refine ⟨1, .of_forall fun x hF => ?_⟩
  simp only [realWithHeads_pow_defined_iff, realWithHeads_pow_eq] at hF ⊢
  obtain ⟨⟨⟨hXm, hFq⟩, hX, hU⟩, -, hV⟩ := hF
  have hN := (rpow_mul_of_defined hX 2).1
  have eqP := opposite_real_product a1 a2 b1 b2 he hX
  rw [eqP]
  have hL := RealRule.pos_of_not_int hp hU
  have hR := RealRule.pos_of_not_int hp hV
  have hLR := mul_pos hL hR
  simp only [Real.mul_rpow hL.le hR.le]
  have hK := (Real.rpow_pos_of_pos hLR
    (p + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p])).ne'
  rw [Real.mul_rpow hL.le hR.le] at hK
  refine ⟨⟨⟨hXm, hFq⟩, hN, .inl hLR⟩, ?_, ?_, by ring⟩
  · exact ⟨⟨⟨hX, hk, .inl hL⟩, hX, hk, .inl hR⟩, ⟨hN, hk, .inl hLR⟩, hK⟩
  · exact mul_inv_cancel₀ hK

end OSR.Rubi
