module

public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules002To048
public import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.LinearCombinationSums
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated.heads rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated.heads rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule002PolynomialTimesBinomialPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated.heads rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated.heads rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule040PolynomialOverBinomialUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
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

theorem rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting.heads rubi01_01_03_07Rule048PolynomialTimesTwoBinomialPowersRewriting .complex :=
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

theorem rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting.heads rubi01_01_03_07Rule003PolynomialTimesBinomialPowerRewriting .complex :=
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

theorem rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting.heads rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting .complex :=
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

theorem rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting.heads rubi01_01_03_07Rule024PolynomialOverCubicBinomialRewriting .complex :=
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

theorem rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E hE => rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule025PolynomialOverCubicBinomialRewriting.heads]) _ rfl)⟩

end

end OSR.Rubi
