module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_11.StatedRules002To010
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PolynomialCoefficients
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ShiftedPowerProducts
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated.heads rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated.heads rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩


open OSR.Toolkit in
private theorem antiderivative_of_quadratic_coefficients {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm.conditions rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm.body rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm.result := by
  intro env hc t hF
  have K := LP.toInterpretationLawsNearPoint.toInterpretationLaws.pow
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm, ConditionHoldsWithPowers, Expr.closed, Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or, true_or, or_true, toInt?_ofNat, false_implies, Int.reduceNeg, Int.reduceLT, implies_true, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, evalBodies,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers,
    String.reduceEq, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_eq_true,
    true_and, and_true, ne_eq, not_false_eq_true, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    zpow_neg, zpow_one, zpow_ofNat, pow_one, toInt_ofNat, exists_eq_left', Option.some.injEq, exists_const,
    K.pow_two, K.pow_neg_one] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  obtain ⟨⟨_, hpoly⟩, ⟨_, hdegree⟩, ⟨_, hleading⟩, hm, ⟨_, hlinear⟩, ⟨_, hcoeff⟩, hc0, _, ha, hb, _⟩ := hc
  have hf := (hP _ _).1 hpoly
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf (Or.inr hdegree.symm)
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  rw [hk2.2] at hleading
  rw [hk1.2] at hlinear
  rw [hk2.2, hk0.2] at hcoeff
  have hsum : m + 2 * p + 3 ≠ 0 := by
    intro h
    have hm1 : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
    rw [h, mul_zero, add_zero] at hcoeff
    exact (mul_ne_zero (mul_ne_zero ha hleading) hm1) hcoeff
  have hD := mul_ne_zero (mul_ne_zero hb hc0) hsum
  have hm' := hF.self_of_nhds.1.1
  have hp' := hF.self_of_nhds.2
  have hquad : HasDerivAt (fun v => a + b * v ^ 2) (2 * b * t) t := by
    convert (((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a using 1
    ring
  refine ⟨hF.mono fun v hv' => ?_, ?_⟩
  · exact ⟨⟨⟨⟨⟨t, hF.self_of_nhds.1.2⟩, hk2.1⟩, K.defined_add_one hv'.1.1⟩,
      K.defined_add_one hv'.2⟩, Or.inr (K.defined_neg_one hD)⟩
  rw [hk2.2, hv t, hlinear, zero_mul, add_zero]
  simp only [mul_assoc k2]
  have h := OSR.Toolkit.PowerDerivativeLaws.hasDerivAt_mul_shifted_powers K
    ((hasDerivAt_id' t).const_mul c) hquad hm' hp'
  refine ((h.mul_const _).const_mul k2).congr_deriv ?_
  let D := b * c * (m + 2 * p + 3)
  let S := (m + 1) * (c * 1) * (a + b * t ^ 2) + (p + 1) * (2 * b * t) * (c * t)
  have he : k2 * S = (k0 + k2 * t ^ 2) * D := by
    dsimp only [S, D]
    linear_combination c * hcoeff
  generalize P.pow (c * t) m = u, P.pow (a + b * t ^ 2) p = v
  change k2 * (u * v * S * D⁻¹) = u * (k0 + k2 * t ^ 2) * v
  calc
    _ = u * v * (k2 * S) * D⁻¹ := by ring
    _ = _ := by rw [he, ← mul_assoc (u * v) _ D, mul_assoc _ D, mul_inv_cancel₀ hD, mul_one]; ring

theorem rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm.heads rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm .real :=
  ⟨by simp [rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => antiderivative_of_quadratic_coefficients (OSR.Toolkit.PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm.heads]) _ rfl)⟩

theorem rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm.heads rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => antiderivative_of_quadratic_coefficients (OSR.Toolkit.PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_02_11Rule002XPowerTimesPolynomialTimesQuadraticBinomialPowerClosedForm.heads]) _ rfl)⟩

end

end OSR.Rubi
