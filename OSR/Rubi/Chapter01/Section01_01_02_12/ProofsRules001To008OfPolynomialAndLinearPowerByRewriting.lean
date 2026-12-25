module

public import OSR.Rubi.Chapter01.Section01_01_02_12.StatedRules001To016
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_02_12Rule003LinearPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule003LinearPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated.heads rubi01_01_02_12Rule003LinearPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_12Rule003LinearPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_02_12Rule003LinearPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule003LinearPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated.heads rubi01_01_02_12Rule003LinearPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_12Rule003LinearPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨-, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn2 : -d + e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-d + e * x) * (c * (d + e
        * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := (k1 : 𝕜)) (r := c ^ k1
      * (-d + e * x) ^ k1 * (d + e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * (-d + e * x) * (d + e * x)
          * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hb1 : (d + e * x) ^ k1 = (d + e * x) ^ k1 := rfl
  have hp2 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜)) (r := P.pow (d + e * x) m * (d + e
      * x) ^ k1) 1 k1 H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ≠ 0 := by
    rw [show -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = (c * (-d + e
        * x)) / (e ^ 2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (H5) (hn2)) (pow_ne_zero _ H2)
  have hp3 := L.pow_eq_of_zpow_eq (v := -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹
      * x) (e := (k1 : 𝕜)) (r := c ^ k1 * (-d + e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = c * (-d + e * x)
          * e ^ (-2 : ℤ) by (field_simp), mul_zpow, mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hp2.1, ⟨H1, H2⟩, hp3.1⟩, H8⟩, ?_⟩
  ring

theorem rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_02_12Rule008LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨hD, -⟩, h4⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have q := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => d + e * v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C d + .C e * .X, fun v => ⟨trivial, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at q
  have p1 := L.shift (e := m + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨p1.1, ⟨⟨s1, x, trivial⟩, q.1⟩⟩, h4⟩, ?_⟩
  linear_combination P.pow (d + e * x) m * P.pow (a + c * x ^ 2) p * q.2

theorem rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_01_02_12Rule001LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, hq, ⟨-, h2⟩, hd, he, -⟩ := hc
  obtain ⟨⟨hA, -⟩, hT⟩ := hF
  have h3 := L.pow.ne_zero _ _ hA
  have h4 := L.pow.ne_zero _ _ hT
  have h5 : (d + e * x) * (a * e + c * d * x) = d * e * (a + c
      * x ^ 2) := by linear_combination x * hq
  have h6 : a * e + c * d * x ≠ 0 := right_ne_zero_of_mul (h5 ▸ mul_ne_zero (mul_ne_zero hd he) h4)
  have h7 : d * e * ((d + e * x)⁻¹ * (a + c * x ^ 2)) = a * e + c * d * x := by
    rw [← mul_assoc, mul_comm (d * e), mul_assoc, ← h5, inv_mul_cancel_left₀ h3]
  have q := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => a * e + c * d * v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C (a * e) + .C (c * d) * .X, fun v => ⟨trivial, by simp⟩⟩ ⟨x,
        h6⟩ x
  dsimp only [Heads.polynomialQuotient] at q
  have p1 := L.shift (e := m + -1 * 1) 1 (-1) hA rfl (by push_cast; ring) rfl
  have p2 := L.shift (e := p + 1) 1 1 hT rfl (by push_cast; ring) rfl
  rw [p1.2, p2.2, zpow_one, zpow_one, zpow_one, zpow_neg_one]
  refine ⟨⟨⟨p1.1, ⟨⟨s1, x, trivial⟩, q.1⟩⟩, p2.1⟩, ?_⟩
  linear_combination P.pow (d + e * x) m * P.pow (a + c * x ^ 2) p * (q.2 + I.ext.bind _ _ _ * h7)

theorem rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_01_02_12Rule004LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  exact ⟨⟨h3, h1, h2⟩, by ring⟩

theorem rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E _ => rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E _ => rubi01_01_02_12Rule006LinearPowerTimesPolynomialTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
