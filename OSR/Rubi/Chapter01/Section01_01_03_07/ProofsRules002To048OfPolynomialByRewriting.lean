module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules002To048
public import OSR.Toolkit.LinearCombinationPolynomials
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.LinearCombinationSums
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.QuarticRootPrimitives
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated.heads rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated.heads rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated.heads rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated.heads rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting.body rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting.result rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2,
      env "b2" = b2 at *
  obtain ⟨-, hq1, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2]
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(a2 * b1) / b2) ∧ I.lt 0 a2) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · exact hHo1
    · exact hHo2
  have hj1 := L.conj (-(a2 * b1) / b2 + b1 * P.pow x n) (a2 + b2 * P.pow x n) (-(a2
      * b1) / b2) a2 p hc_1 (by field_simp; ring)
  have hs_1 : -(a2 * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2 = (-(a2 * b1) / b2 + b1 * P.pow x n)
      * (a2 + b2 * P.pow x n) := by field_simp; ring
  have hp2 : P.powDefined (-(a2 * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2) p ∧ P.pow (-(a2
      * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2) p = P.pow (-(a2 * b1) / b2 + b1 * P.pow x n) p
      * P.pow (a2 + b2 * P.pow x n) p := by
    rw [hs_1]
    exact ⟨hj1.1.2 ⟨H9, H11⟩, hj1.2 (hj1.1.2 ⟨H9, H11⟩)⟩
  simp only [hp2.2]
  refine ⟨⟨H7, hp1.1, hp2.1⟩, ?_⟩
  ring

theorem rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting.heads rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting.heads rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.conditions rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.body rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.result rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨-, h4⟩ := hF
  have r := polynomialQuotient_mul_self_of_constant_coefficient_zero hP hQ hC (g := ⟨fun v => v, fun _ => True⟩) h1 h2
    (fun _ => ⟨trivial, rfl⟩) x
  dsimp only [Heads.polynomialQuotient] at r
  refine ⟨⟨⟨⟨s1, x, trivial⟩, r.1⟩, h4⟩, ?_⟩
  linear_combination P.pow (a + b * P.pow x n) p * r.2

theorem rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.heads rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialCoefficient],
      fun E hE => rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.heads rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialCoefficient],
      fun E hE => rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.conditions rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.body rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.result rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨k, hk⟩, hk0, -, ⟨-, h2⟩, -, -, hb, -⟩ := hc
  obtain ⟨hX, hx, hD⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have h4 := L.pow.ne_zero _ _ hx
  obtain ⟨K, hK, hn⟩ := L.exists_pos_nat_eq_of_int_pos k hk hk0
  have e1 : I.toInt? n = some (K : ℤ) := toInt_nat I K hn
  have e2 := (L.pow_eq_of_zpow_eq (v := x) (e := n) K h4 (by rw [hn]; push_cast; rfl) (zpow_natCast x K)).2
  simp only [e1, zpow_natCast] at h2 ⊢
  rw [e2] at hD h3 ⊢
  have q := poly_quotient_mul hP hQ hR hI
    (g := ⟨fun v => a + b * v ^ K, fun v => ∃ n, some (K : ℤ) = some n ∧ (n < 0 → ¬v = 0)⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C a + .C b * .X ^ K, fun v => ⟨natural_power_definedness_condition K v, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at q
  have p1 := L.shift (e := p + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨s1, x, natural_power_definedness_condition K x⟩, q.1⟩, hx, p1.1⟩, ?_⟩
  linear_combination P.pow (a + b * x ^ K) p * q.2

theorem rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.heads rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.identicallyEqual],
      fun E hE => rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.heads rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.identicallyEqual],
      fun E hE => rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.conditions rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.body rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.result rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -, ⟨⟨⟨-, -, -, h3⟩, -, -, h4⟩, hq⟩, ha, hb⟩ := hc
  obtain ⟨-, hD⟩ := hF
  have hf := (hP _ _).1 h1
  have hv := eval_eq_coefficients_of_natDegree_lt_three hC hf ((natDegree_eq_of_exponent_head_eq hX 2 (by rw [Nat.cast_ofNat]; exact h2)).trans_lt (by decide)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.polynomialCoefficient] at hv d0 d1 d2
  simp only [s1, d0, d2, true_and, and_true]
  rw [hv]
  replace h3 := h3.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 3 (by decide) (by norm_num))
  replace h4 := h4.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 2 3 (by decide) (by norm_num))
  have p1 := L.shift (e := 2 * 3⁻¹) 2 0 h3 rfl (by push_cast; ring) rfl
  have h5 := L.root_power_pow_eq_self h3 3 (by norm_num)
  have h6 := L.pow_ne h3
  rw [p1.2, zpow_zero, mul_one] at hq
  generalize I.ext.bind _ [fun v => I.ext.fn "P2" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2" [v]] [2] = c2 at *
  generalize P.pow (a * b⁻¹) (1 * 3⁻¹) = q at *
  replace hq : c0 + -1 * c1 * q + c2 * q ^ 2 = 0 := by rw [← hq]; norm_cast
  obtain rfl : a = b * q ^ 3 := by rw [h5]; field_simp
  have e1 : b * q ^ 3 + b * x ^ 3 = b * ((q + x) * (q ^ 2 + -1 * q * x + x ^ 2)) := by ring
  rw [e1] at hD ⊢
  have h7 := right_ne_zero_of_mul hD
  have h8 := right_ne_zero_of_mul h7
  have h9 := left_ne_zero_of_mul h7
  obtain rfl : c0 = c1 * q - c2 * q ^ 2 := by linear_combination hq
  refine ⟨⟨⟨hb, .inr h3⟩, ⟨⟨hb, .inr h3⟩, hb, .inr h3⟩, h8⟩, ⟨⟨hb, .inr h3⟩, ha⟩, ?_⟩
  generalize q ^ 2 + -1 * q * x + x ^ 2 = B at *
  field_simp
  ring

theorem rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.conditions rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.body rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.result rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -, ⟨⟨⟨-, -, -, h3⟩, -, -, h4⟩, hq⟩, ha, hb⟩ := hc
  obtain ⟨-, hD⟩ := hF
  have hf := (hP _ _).1 h1
  have hv := eval_eq_coefficients_of_natDegree_lt_three hC hf ((natDegree_eq_of_exponent_head_eq hX 2 (by rw [Nat.cast_ofNat]; exact h2)).trans_lt (by decide)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.polynomialCoefficient] at hv d0 d1 d2
  simp only [s1, d0, d1, true_and, and_true]
  rw [hv]
  replace h3 := h3.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 3 (by decide) (by norm_num))
  replace h4 := h4.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 2 3 (by decide) (by norm_num))
  have p1 := L.shift (e := 2 * 3⁻¹) 2 0 h3 rfl (by push_cast; ring) rfl
  have h5 := L.root_power_pow_eq_self h3 3 (by norm_num)
  have h6 := L.pow_ne h3
  rw [p1.2, zpow_zero, mul_one] at hq
  generalize I.ext.bind _ [fun v => I.ext.fn "P2" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2" [v]] [2] = c2 at *
  generalize P.pow (-1 * a * b⁻¹) (1 * 3⁻¹) = q at *
  replace hq : c0 + c1 * q + c2 * q ^ 2 = 0 := by rw [← hq]; norm_cast
  obtain rfl : a = -b * q ^ 3 := by rw [h5]; field_simp
  have e1 : -b * q ^ 3 + b * x ^ 3 = b * ((x - q) * (q ^ 2 + q * x + x ^ 2)) := by ring
  rw [e1] at hD ⊢
  have h7 := right_ne_zero_of_mul hD
  have h8 := right_ne_zero_of_mul h7
  have h9 := left_ne_zero_of_mul h7
  obtain rfl : c0 = -(c1 * q) - c2 * q ^ 2 := by linear_combination hq
  refine ⟨⟨⟨⟨hb, .inr h3⟩, hb, .inr h3⟩, ⟨⟨hb, .inr h3⟩, hb, .inr h3⟩, h8⟩, ⟨⟨hb, .inr h3⟩, ha⟩, ?_⟩
  generalize q ^ 2 + q * x + x ^ 2 = B at *
  field_simp
  ring

theorem rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads]) _ rfl)⟩

open OSR.Toolkit in
private theorem antiderivative_of_quartic_coefficients {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm.conditions rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm.body rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm.result := by
  intro env hc t hF
  let L := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  have pow_four (v : 𝕜) : P.pow v 4 = v ^ 4 := by simpa using L.pow_int (u := v) 4
  have pow_three (v : 𝕜) : P.pow v 3 = v ^ 3 := by simpa using L.pow_int (u := v) 3
  have toInt_neg_one : I.toInt? (-1 : 𝕜) = some (-1) := by simp
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm, ConditionHoldsWithPowers, Expr.closed, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or, true_or, or_true, toInt?_ofNat, false_implies, Int.reduceNeg, Int.reduceLT, implies_true, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, evalBodies,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers,
    String.reduceEq, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_eq_true,
    true_and, and_true, ne_eq, not_false_eq_true, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    zpow_neg, zpow_one, zpow_ofNat, pow_one, toInt_ofNat, exists_eq_left', Option.some.injEq, exists_const,
    L.pow.pow_neg_one, L.pow.pow_two, pow_four, pow_three, toInt_neg_one, Int.reduceNeg, Int.reduceLT, true_implies] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨_, hpoly⟩, ⟨_, hdegree⟩, ⟨_, h4⟩, ⟨_, h2⟩, ⟨_, hrel⟩, ha, hb⟩ := hc
  let q : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "P4" [v], fun v => I.ext.fnDefined "P4" [v]⟩
  have hf : Heads.IsPolynomialFunction q := (hP _ _).1 hpoly
  have hn := natDegree_eq_of_exponent_head_eq hX (f := q) 4 (by simpa only [Nat.cast_ofNat, Heads.polynomialDegree, q] using hdegree)
  have hlt : (Heads.polynomialOfFunction q.val).natDegree < 5 := by rw [hn]; decide
  obtain ⟨hd0, hk0⟩ := coefficient_head_eq_polynomial_coeff hC hf 0 (by norm_num : (0 : 𝕜) = (0 : ℕ))
  obtain ⟨hd1, hk1⟩ := coefficient_head_eq_polynomial_coeff hC hf 1 (by norm_num : (1 : 𝕜) = (1 : ℕ))
  obtain ⟨hd2, hk2⟩ := coefficient_head_eq_polynomial_coeff hC hf 2 (by norm_num : (2 : 𝕜) = (2 : ℕ))
  obtain ⟨hd3, hk3⟩ := coefficient_head_eq_polynomial_coeff hC hf 3 (by norm_num : (3 : 𝕜) = (3 : ℕ))
  obtain ⟨hd4, hk4⟩ := coefficient_head_eq_polynomial_coeff hC hf 4 (by norm_num : (4 : 𝕜) = (4 : ℕ))
  dsimp only [Heads.polynomialCoefficient, q] at hd0 hk0 hd1 hk1 hd2 hk2 hd3 hk3 hd4 hk4
  simp only [hk0, hk1, hk2, hk3, hk4] at h4 h2 hrel ⊢
  have hv := eval_coefficients hf hlt t
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one] at hv
  let u := fun v : 𝕜 => a + b * v ^ 4
  have hu : HasDerivAt u (4 * b * t ^ 3) t := by
    unfold u
    convert (((hasDerivAt_id' t).fun_pow 4).const_mul b).const_add a using 1
    ring
  let k0 := (Heads.polynomialOfFunction q.val).coeff 0
  let k1 := (Heads.polynomialOfFunction q.val).coeff 1
  let k2 := (Heads.polynomialOfFunction q.val).coeff 2
  let k3 := (Heads.polynomialOfFunction q.val).coeff 3
  let k4 := (Heads.polynomialOfFunction q.val).coeff 4
  let f := fun v : 𝕜 => -(a * k3 + 2 * a * k4 * v + -1 * b * k1 * v ^ 2)
  have hd : HasDerivAt f (-2 * a * k4 + 2 * b * k1 * t) t := by
    unfold f
    convert ((((hasDerivAt_id' t).const_mul (2 * a * k4)).const_add (a * k3)).fun_add (((hasDerivAt_id' t).fun_pow 2).const_mul (-1 * b * k1))).fun_neg using 1
    ring
  have hk : (2 * a * b) ≠ 0 := by apply_rules [mul_ne_zero, two_ne_zero]
  have hp {v : 𝕜} (hv : (∃ z, I.toInt? (3 * 2⁻¹ : 𝕜) = some z ∧ (z < 0 → u v ≠ 0)) ∨
      P.powDefined (u v) (3 * 2⁻¹)) : P.powDefined (u v) (3 * 2⁻¹) := by
    refine hv.resolve_left ?_
    rintro ⟨z, hz, -⟩
    have hz' := (I.toInt?_eq _ _).mp hz
    have hi : ((2 * z : ℤ) : 𝕜) = 3 := by push_cast; rw [← hz']; field_simp
    have : (2 * z : ℤ) = 3 := Int.cast_injective (by simpa using hi : ((2 * z : ℤ) : 𝕜) = ((3 : ℤ) : 𝕜))
    omega
  refine ⟨hF.mono fun v hv' => ?_, ?_⟩
  · obtain ⟨hr, hu0, _⟩ := L.pow_three_halves (hp hv'.2.1.2)
    have hs : ∃ v, q.dom v := ⟨t, hF.self_of_nhds.1⟩
    exact ⟨⟨⟨⟨hs, hd3⟩, hs, hd4⟩, hs, hd1⟩, hr, Or.inl (mul_ne_zero hk (L.root_ne_zero hr hu0))⟩
  have h := (L.hasDerivAt_div_scaled_root_of_three_halves hd hu (hp hF.self_of_nhds.2.1.2) hk)
  have hfun := h.congr_deriv (show _ = (q.val t * (P.pow (u t) (3 * 2⁻¹))⁻¹) by
    have he : (-2 * a * k4 + 2 * b * k1 * t) * u t - f t * (2⁻¹ * (4 * b * t ^ 3)) = ((k0 + k1 * t + k2 * t ^ 2 + k3 * t ^ 3 + k4 * t ^ 4)) * (2 * a * b) := by
      change k2 = 0 at h2
      change b * k0 + a * k4 = 0 at hrel
      dsimp only [u, f]
      rw [show (2⁻¹ : 𝕜) * (4 * b * t ^ 3) = 2 * b * t ^ 3 by field_simp; ring]
      linear_combination -2 * a * hrel - 2 * a * b * t ^ 2 * h2
    change q.val t = _ at hv
    rw [he, hv]
    generalize (P.pow (u t) (3 * 2⁻¹))⁻¹ = r
    generalize (2 * a * b) = d at hk ⊢
    rw [mul_assoc _ d d⁻¹, mul_inv_cancel₀ hk, mul_one])
  simpa only [f, u, q, k0, k1, k2, k3, k4, neg_one_mul] using hfun


theorem rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm .real :=
  ⟨by simp [rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => antiderivative_of_quartic_coefficients (OSR.Toolkit.PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => antiderivative_of_quartic_coefficients (OSR.Toolkit.PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule008PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)⟩

open OSR.Toolkit in
private theorem antiderivative_of_sextic_coefficients {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm.conditions rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm.body rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm.result := by
  intro env hc t hF
  let L := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  have pow_four (v : 𝕜) : P.pow v 4 = v ^ 4 := by simpa using L.pow_int (u := v) 4
  have pow_three (v : 𝕜) : P.pow v 3 = v ^ 3 := by simpa using L.pow_int (u := v) 3
  have toInt_neg_one : I.toInt? (-1 : 𝕜) = some (-1) := by simp
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm, ConditionHoldsWithPowers, Expr.closed, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or, true_or, or_true, toInt?_ofNat, false_implies, Int.reduceNeg, Int.reduceLT, implies_true, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, evalBodies,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers,
    String.reduceEq, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_eq_true,
    true_and, and_true, ne_eq, not_false_eq_true, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    zpow_neg, zpow_one, zpow_ofNat, pow_one, toInt_ofNat, exists_eq_left', Option.some.injEq, exists_const,
    L.pow.pow_neg_one, L.pow.pow_two, pow_four, pow_three, toInt_neg_one, Int.reduceNeg, Int.reduceLT, true_implies] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨_, hpoly⟩, ⟨_, hdegree⟩, ⟨_, h6⟩, ⟨_, h1⟩, ⟨_, h5⟩, ⟨_, hrel2⟩, ⟨_, hrel⟩, ha, hb⟩ := hc
  let q : PartialFunction 𝕜 := ⟨fun v => I.ext.fn "P6" [v], fun v => I.ext.fnDefined "P6" [v]⟩
  have hf : Heads.IsPolynomialFunction q := (hP _ _).1 hpoly
  have hn := natDegree_eq_of_exponent_head_eq hX (f := q) 6 (by simpa only [Nat.cast_ofNat, Heads.polynomialDegree, q] using hdegree)
  have hlt : (Heads.polynomialOfFunction q.val).natDegree < 7 := by rw [hn]; decide
  obtain ⟨hd0, hk0⟩ := coefficient_head_eq_polynomial_coeff hC hf 0 (by norm_num : (0 : 𝕜) = (0 : ℕ))
  obtain ⟨hd1, hk1⟩ := coefficient_head_eq_polynomial_coeff hC hf 1 (by norm_num : (1 : 𝕜) = (1 : ℕ))
  obtain ⟨hd2, hk2⟩ := coefficient_head_eq_polynomial_coeff hC hf 2 (by norm_num : (2 : 𝕜) = (2 : ℕ))
  obtain ⟨hd3, hk3⟩ := coefficient_head_eq_polynomial_coeff hC hf 3 (by norm_num : (3 : 𝕜) = (3 : ℕ))
  obtain ⟨hd4, hk4⟩ := coefficient_head_eq_polynomial_coeff hC hf 4 (by norm_num : (4 : 𝕜) = (4 : ℕ))
  obtain ⟨hd5, hk5⟩ := coefficient_head_eq_polynomial_coeff hC hf 5 (by norm_num : (5 : 𝕜) = (5 : ℕ))
  obtain ⟨hd6, hk6⟩ := coefficient_head_eq_polynomial_coeff hC hf 6 (by norm_num : (6 : 𝕜) = (6 : ℕ))
  dsimp only [Heads.polynomialCoefficient, q] at hd0 hk0 hd1 hk1 hd2 hk2 hd3 hk3 hd4 hk4
  dsimp only [Heads.polynomialCoefficient, q] at hd5 hk5 hd6 hk6
  simp only [hk0, hk1, hk2, hk3, hk4, hk5, hk6] at h6 h1 h5 hrel2 hrel ⊢
  have hv := eval_coefficients hf hlt t
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one] at hv
  let u := fun v : 𝕜 => a + b * v ^ 4
  have hu : HasDerivAt u (4 * b * t ^ 3) t := by
    unfold u
    convert (((hasDerivAt_id' t).fun_pow 4).const_mul b).const_add a using 1
    ring
  let k0 := (Heads.polynomialOfFunction q.val).coeff 0
  let k1 := (Heads.polynomialOfFunction q.val).coeff 1
  let k2 := (Heads.polynomialOfFunction q.val).coeff 2
  let k3 := (Heads.polynomialOfFunction q.val).coeff 3
  let k4 := (Heads.polynomialOfFunction q.val).coeff 4
  let k5 := (Heads.polynomialOfFunction q.val).coeff 5
  let k6 := (Heads.polynomialOfFunction q.val).coeff 6
  let f := fun v : 𝕜 => -(a * k3 + -1 * 2 * b * k0 * v + -1 * 2 * a * k6 * v ^ 3)
  have hd : HasDerivAt f (2 * b * k0 + 6 * a * k6 * t ^ 2) t := by
    unfold f
    convert ((((hasDerivAt_id' t).const_mul (-1 * 2 * b * k0)).const_add (a * k3)).fun_add (((hasDerivAt_id' t).fun_pow 3).const_mul (-1 * 2 * a * k6))).fun_neg using 1
    ring
  have hk : (2 * a * b) ≠ 0 := by apply_rules [mul_ne_zero, two_ne_zero]
  have hp {v : 𝕜} (hv : (∃ z, I.toInt? (3 * 2⁻¹ : 𝕜) = some z ∧ (z < 0 → u v ≠ 0)) ∨
      P.powDefined (u v) (3 * 2⁻¹)) : P.powDefined (u v) (3 * 2⁻¹) := by
    refine hv.resolve_left ?_
    rintro ⟨z, hz, -⟩
    have hz' := (I.toInt?_eq _ _).mp hz
    have hi : ((2 * z : ℤ) : 𝕜) = 3 := by push_cast; rw [← hz']; field_simp
    have : (2 * z : ℤ) = 3 := Int.cast_injective (by simpa using hi : ((2 * z : ℤ) : 𝕜) = ((3 : ℤ) : 𝕜))
    omega
  refine ⟨hF.mono fun v hv' => ?_, ?_⟩
  · obtain ⟨hr, hu0, _⟩ := L.pow_three_halves (hp hv'.2.1.2)
    have hs : ∃ v, q.dom v := ⟨t, hF.self_of_nhds.1⟩
    exact ⟨⟨⟨⟨hs, hd3⟩, hs, hd0⟩, hs, hd6⟩, hr, Or.inl (mul_ne_zero hk (L.root_ne_zero hr hu0))⟩
  have h := (L.hasDerivAt_div_scaled_root_of_three_halves hd hu (hp hF.self_of_nhds.2.1.2) hk)
  have hfun := h.congr_deriv (show _ = (q.val t * (P.pow (u t) (3 * 2⁻¹))⁻¹) by
    have he : (2 * b * k0 + 6 * a * k6 * t ^ 2) * u t - f t * (2⁻¹ * (4 * b * t ^ 3)) = ((k0 + k1 * t + k2 * t ^ 2 + k3 * t ^ 3 + k4 * t ^ 4 + k5 * t ^ 5 + k6 * t ^ 6)) * (2 * a * b) := by
      change k1 = 0 at h1
      change k5 = 0 at h5
      change b * k2 + -1 * 3 * a * k6 = 0 at hrel2
      change b * k0 + a * k4 = 0 at hrel
      dsimp only [u, f]
      rw [show (2⁻¹ : 𝕜) * (4 * b * t ^ 3) = 2 * b * t ^ 3 by field_simp; ring]
      linear_combination -2 * a * b * t * h1 - 2 * a * b * t ^ 5 * h5 - 2 * a * t ^ 2 * hrel2 - 2 * b * t ^ 4 * hrel
    change q.val t = _ at hv
    rw [he, hv]
    generalize (P.pow (u t) (3 * 2⁻¹))⁻¹ = r
    generalize (2 * a * b) = d at hk ⊢
    rw [mul_assoc _ d d⁻¹, mul_inv_cancel₀ hk, mul_one])
  simpa only [f, u, q, k0, k1, k2, k3, k4, k5, k6, neg_one_mul] using hfun


theorem rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm .real :=
  ⟨by simp [rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => antiderivative_of_sextic_coefficients (OSR.Toolkit.PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => antiderivative_of_sextic_coefficients (OSR.Toolkit.PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule009PolynomialOverQuarticBinomialToThreeHalvesClosedForm.heads]) _ rfl)⟩

end

end OSR.Rubi
