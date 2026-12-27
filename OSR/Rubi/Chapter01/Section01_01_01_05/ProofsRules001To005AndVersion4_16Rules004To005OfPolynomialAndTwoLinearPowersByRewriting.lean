module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_05.StatedRules001To007AndUnreleasedRules006To008AndVersion4_16Rules004To005
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_01_05Rule005PolynomialTimesTwoLinearPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule005PolynomialTimesTwoLinearPowersUnevaluated.heads rubi01_01_01_05Rule005PolynomialTimesTwoLinearPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule005PolynomialTimesTwoLinearPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_01_05Rule005PolynomialTimesTwoLinearPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule005PolynomialTimesTwoLinearPowersUnevaluated.heads rubi01_01_01_05Rule005PolynomialTimesTwoLinearPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule005PolynomialTimesTwoLinearPowersUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_01_05Version4_16Rule005PolynomialTimesTwoLinearPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Version4_16Rule005PolynomialTimesTwoLinearPowersUnevaluated.heads rubi01_01_01_05Version4_16Rule005PolynomialTimesTwoLinearPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Version4_16Rule005PolynomialTimesTwoLinearPowersUnevaluated.heads, Heads.isPolynomial, Heads.polynomialDegree], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_01_05Version4_16Rule005PolynomialTimesTwoLinearPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Version4_16Rule005PolynomialTimesTwoLinearPowersUnevaluated.heads rubi01_01_01_05Version4_16Rule005PolynomialTimesTwoLinearPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Version4_16Rule005PolynomialTimesTwoLinearPowersUnevaluated.heads, Heads.isPolynomial, Heads.polynomialDegree], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting.conditions rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting.body rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting.result rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨-, ⟨k1, hi1⟩, -, H1, H2, H3⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H5 (by ring)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) H5
      (by push_cast; ring) (by rw [hb1])
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))⟩, ⟨H4, hp2.1⟩, H6⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hs1 := L.root_sq _ hr1
  generalize I.root (c + d * x) 2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize I.ext.fn "Px" [x] = X3 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : (-(d * x) + X1 ^ 2) + d * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting.heads rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting.heads rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting.conditions rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting.body rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting.result rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨-, hq1, rfl, Ho1, Ho2, H1, H2, H3, H4⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hc_1 : (∃ k : ℤ, m = k) ∨ (I.lt 0 (-(b * c) / d) ∧ I.lt 0 c) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · exact hHo1
    · exact hHo2
  have hj1 := L.conj (-(b * c) / d + b * x) (c + d * x) (-(b
      * c) / d) c m hc_1 (by field_simp; ring)
  have hs_1 : -(b * c) / d * c + b * d * x ^ 2 = (-(b * c) / d + b * x) * (c + d
      * x) := by field_simp; ring
  have hp1 : P.powDefined (-(b * c) / d * c + b * d * x ^ 2) m ∧ P.pow (-(b * c) / d * c + b * d
      * x ^ 2) m = P.pow (-(b * c) / d + b * x) m * P.pow (c + d * x) m := by
    rw [hs_1]
    exact ⟨hj1.1.2 ⟨H6, H7⟩, hj1.2 (hj1.1.2 ⟨H6, H7⟩)⟩
  simp only [hp1.2]
  refine ⟨⟨H5, hp1.1⟩, ?_⟩
  ring

theorem rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting.heads rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting.heads rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.conditions rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.body rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.result rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, hD⟩, h4⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have q := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => a + b * v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C a + .C b * .X, fun v => ⟨trivial, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at q
  have p1 := L.shift (e := m + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨⟨s1, x, trivial⟩, q.1⟩, p1.1⟩, h4⟩, ?_⟩
  linear_combination P.pow (a + b * x) m * P.pow (c + d * x) n * q.2

theorem rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.heads rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.heads]) _ rfl)⟩

theorem rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.heads rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_01_01_05Rule003PolynomialTimesTwoLinearPowersRewriting.heads]) _ rfl)⟩

theorem rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting.conditions rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting.body rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting.result rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨-, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨⟨hX, h1⟩, h2⟩ := hF
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.root_of_half _ _ k h1 (by rw [← hk]; ring)
  have h5 := L.root_ne_zero h4 h3
  have p1 := L.pow_eq_of_half_integer_exponent (e := n) (k - 1) h1 (by push_cast; linear_combination hk) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := n + 1 * 2⁻¹) k h3 hk rfl
  refine ⟨⟨⟨h4, h5⟩, ⟨hX, p2.1⟩, h2⟩, ?_⟩
  rw [p1.2, p2.2, zpow_sub_one₀ h3]
  have h6 := L.root_sq _ h4
  generalize (c + d * x) ^ k = U
  generalize I.root (c + d * x) 2 = r at *
  generalize c + d * x = B at *
  subst h6
  field_simp

theorem rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting.heads rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E _ => rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting.heads rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree],
      fun E _ => rubi01_01_01_05Version4_16Rule004PolynomialTimesLinearPowerOverLinearRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
