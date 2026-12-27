module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_09.StatedRules001To020
public import OSR.Toolkit.LinearCombinationPolynomials
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting.conditions rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting.body rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting.result rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e,
      env "f" = f, env "q" = q at *
  obtain ⟨-, hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : c = a * f / d := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain rfl : b = a * e / d := (eq_div_iff (H5)).2 (by linear_combination hq2)
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (a * f / d * f⁻¹)) := by
    rcases Ho1 with h | ⟨-, hHo1⟩
    · exact Or.inl h
    refine Or.inr ?_
    · rw [show a * f / d * f⁻¹ = (a * f / d * f⁻¹) by (field_simp)]
      exact hHo1
  have hs_1 : a + a * e / d * x + a * f / d * x ^ 2 = (a * f / d * f⁻¹) * ((d + e * x + f
      * x ^ 2)) := by field_simp
  have hk1 := L.scale (a * f / d * f⁻¹) ((d + e * x + f * x ^ 2)) p hc_1 (by rw [← hs_1]; exact H10)
  have hp1 : P.powDefined (a + a * e / d * x + a * f / d * x ^ 2) p ∧ P.pow (a + a * e / d
      * x + a * f / d * x ^ 2) p = P.pow (a * f / d * f⁻¹) p * P.pow (d + e * x + f * x ^ 2) p :=
      ⟨H10, by rw [hs_1, hk1.2.2]⟩
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := d + e * x + f * x ^ 2) (e := p + q) (r := P.pow (d + e * x + f
      * x ^ 2) p * P.pow (d + e * x + f * x ^ 2) q) 1 1 0 hk1.2.1 H11
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H9, hp2.1⟩, ⟨H7, hk1.1⟩, ?_⟩
  ring

theorem rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting.heads rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting.heads rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting.conditions rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting.body rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting.result rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e,
      env "f" = f, env "q" = q at *
  obtain ⟨-, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H3)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn2 : b + 2 * c * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) * ((b + 2 * c
        * x) / (4 * c)) by (field_simp; ring), h, zero_mul])
  have hz1 : (b + 2 * c * x) ^ (2 * k1) = ((b + 2 * c
      * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn2 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero,
      mul_one])
  have hz2 : (2 : 𝕜) ^ (-(2
      * k1)) = (((2 : 𝕜) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := -b ^ 2 / ((-1) * 4 * c) + b * x + c
      * x ^ 2) (e := (k1 : 𝕜)) (r := ((b + 2 * c * x) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹
      * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) ^ (2 : ℤ)
          * (2 : 𝕜) ^ (-2 : ℤ) * c ^ (-1 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul (b + 2 * c * x), ← zpow_mul (2 : 𝕜), ← zpow_mul c,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H3)
      (by ring) (rfl)
  have hn3 : b * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c * x) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hp3 := L.pow_eq_of_zpow_eq (v := b * 2⁻¹ + c * x) (e := 2 * (k1 : 𝕜)) (r := ((b + 2 * c
      * x) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b * 2⁻¹ + c * x = (b + 2 * c * x) * (2 : 𝕜) ^ (-1 : ℤ) by (field_simp), mul_zpow,
          ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨H8, hp3.1⟩, H10⟩, ⟨hp2.1, (zpow_ne_zero k1 H3)⟩, ?_⟩
  ring

theorem rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting.heads rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting.heads rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_01_09Rule003PolynomialTimesTwoQuadraticPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "f" = f,
      env "q" = q at *
  obtain ⟨-, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H3)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn2 : b + 2 * c * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) * ((b + 2 * c
        * x) / (4 * c)) by (field_simp; ring), h, zero_mul])
  have hz1 : (b + 2 * c * x) ^ (2 * k1) = ((b + 2 * c
      * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn2 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero,
      mul_one])
  have hz2 : (2 : 𝕜) ^ (-(2
      * k1)) = (((2 : 𝕜) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := -b ^ 2 / ((-1) * 4 * c) + b * x + c
      * x ^ 2) (e := (k1 : 𝕜)) (r := ((b + 2 * c * x) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹
      * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) ^ (2 : ℤ)
          * (2 : 𝕜) ^ (-2 : ℤ) * c ^ (-1 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul (b + 2 * c * x), ← zpow_mul (2 : 𝕜), ← zpow_mul c,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H3)
      (by ring) (rfl)
  have hn3 : b * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c * x) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hp3 := L.pow_eq_of_zpow_eq (v := b * 2⁻¹ + c * x) (e := 2 * (k1 : 𝕜)) (r := ((b + 2 * c
      * x) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b * 2⁻¹ + c * x = (b + 2 * c * x) * (2 : 𝕜) ^ (-1 : ℤ) by (field_simp), mul_zpow,
          ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨H7, hp3.1⟩, H9⟩, ⟨hp2.1, (zpow_ne_zero k1 H3)⟩, ?_⟩
  ring

theorem rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_01_09Rule004PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion.conditions rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion.body rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion.result rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -, hK, -⟩ := hc
  obtain ⟨-, hD⟩ := hF
  have hf := (hP _ _).1 h1
  have hv := eval_eq_coefficients_of_natDegree_lt_three hC hf ((natDegree_eq_of_exponent_head_eq hX 2 (by rw [Nat.cast_ofNat]; exact h2)).trans_lt (by decide)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.polynomialCoefficient] at hv d0 d1 d2
  simp only [s1, d0, d1, d2, true_and, and_true]
  rw [hv]
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at *
  obtain ⟨hA, hB⟩ := mul_ne_zero_iff.1 hD
  refine ⟨⟨hA, hB⟩, ⟨hK, hK⟩, ?_⟩
  generalize eK : c ^ 2 * d ^ 2 + -1 * b * c * d * e + a * c * e ^ 2 + b ^ 2 * d * f + -1 * 2 * a
      * c * d * f +
      -1 * a * b * e * f + a ^ 2 * f ^ 2 = K at *
  generalize eA : a + b * x + c * x ^ 2 = A at *
  generalize eB : d + e * x + f * x ^ 2 = B at *
  field_simp
  subst eK eA eB
  ring

theorem rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion.heads rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion.heads rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule016PolynomialOverTwoQuadraticsExpansion.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion.conditions rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion.body rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion.result rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -, hK, -⟩ := hc
  obtain ⟨-, hD⟩ := hF
  have hf := (hP _ _).1 h1
  have hv := eval_eq_coefficients_of_natDegree_lt_three hC hf ((natDegree_eq_of_exponent_head_eq hX 2 (by rw [Nat.cast_ofNat]; exact h2)).trans_lt (by decide)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.polynomialCoefficient] at hv d0 d1 d2
  simp only [s1, d0, d1, d2, true_and, and_true]
  rw [hv]
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at *
  obtain ⟨hA, hB⟩ := mul_ne_zero_iff.1 hD
  refine ⟨⟨hA, hB⟩, ⟨hK, hK⟩, ?_⟩
  generalize eK : c ^ 2 * d ^ 2 + b ^ 2 * d * f + -1 * 2 * a * c * d * f + a ^ 2 * f ^ 2 = K at *
  generalize eA : a + b * x + c * x ^ 2 = A at *
  generalize eB : d + f * x ^ 2 = B at *
  field_simp
  subst eK eA eB
  ring

theorem rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion.heads rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion.heads rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_01_09Rule017PolynomialOverProductOfQuadraticAndQuadraticBinomialExpansion.heads]) _ rfl)⟩

end

end OSR.Rubi
