module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules012To113
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules025To081
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialEvenDivision
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.1.2.9: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4⟩ := hc
  obtain ⟨n', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnn : ¬ (n' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hfn : Heads.IsPolynomialFunction (⟨fun v => (f + g * v) ^ (n' : ℤ), fun _ => True⟩ : PartialFunction 𝕜) :=
    ⟨(Polynomial.C f + Polynomial.C g * Polynomial.X) ^ n', fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]⟩⟩
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hfn (d) (e)
      (g := ⟨fun v => d + e * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv
  have p1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜)) (r := (f + g * x) ^ ((n' : ℤ))) ((n' : ℤ)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H3 H3n H3v
  have p2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜) + -1) (r := ((f + g * x) ^ ((n' : ℤ)) * ((f + g * x))⁻¹)) ((n' : ℤ) + (-1)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + c * x ^ 2) (e := p + -1) (r := P.pow (a + c * x ^ 2) p * ((a + c * x ^ 2))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((n' : ℤ)) H2n
  simp only [hv x, hq, hr, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, z0, H1, H2, H3, H1v, H3v, H1n, H2n, H3n, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0 at *
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize (f + g * x) ^ ((n' : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eT1 : a + c * x ^ 2 = Y1 at *
  generalize eD0 : m + 1 = D0 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_09Rule113TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4⟩ := hc
  obtain ⟨p', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnp : ¬ (p' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnp, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hfn : Heads.IsPolynomialFunction (⟨fun v => (a + c * v ^ 2) ^ (p' : ℤ), fun _ => True⟩ : PartialFunction 𝕜) :=
    ⟨(Polynomial.C a + Polynomial.C c * Polynomial.X ^ 2) ^ p', fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]⟩⟩
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hfn (d) (e)
      (g := ⟨fun v => d + e * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv
  have p1 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 2) (e := (p' : 𝕜)) (r := (a + c * x ^ 2) ^ ((p' : ℤ))) ((p' : ℤ)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v
  have p2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * ((f + g * x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 2) (e := (p' : 𝕜) + -1) (r := ((a + c * x ^ 2) ^ ((p' : ℤ)) * ((a + c * x ^ 2))⁻¹)) ((p' : ℤ) + (-1)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g * x)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((p' : ℤ)) H3n
  simp only [hv x, hq, hr, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, z0, H1, H2, H3, H1v, H2v, H1n, H2n, H3n, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0 at *
  generalize P.pow (f + g * x) n = X1 at *
  generalize (a + c * x ^ 2) ^ ((p' : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eT1 : f + g * x = Y1 at *
  generalize eD0 : m + 1 = D0 at *
  generalize eD1 : e * f + -1 * d * g = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_09Rule012TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  obtain ⟨n', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnn : ¬ (n' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hfn : Heads.IsPolynomialFunction (⟨fun v => (f + g * v) ^ (n' : ℤ), fun _ => True⟩ : PartialFunction 𝕜) :=
    ⟨(Polynomial.C f + Polynomial.C g * Polynomial.X) ^ n', fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]⟩⟩
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hfn (a*e) (c*d)
      (g := ⟨fun v => a * e + c * d * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨0, by simpa using mul_ne_zero c4 c5⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv
  have p1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜)) (r := (f + g * x) ^ ((n' : ℤ))) ((n' : ℤ)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H3 H3n H3v
  have p2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜) + -1) (r := ((f + g * x) ^ ((n' : ℤ)) * ((f + g * x))⁻¹)) ((n' : ℤ) + (-1)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + c * x ^ 2) (e := p + -1) (r := P.pow (a + c * x ^ 2) p * ((a + c * x ^ 2))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * (((d + e * x)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((n' : ℤ)) H2n
  simp only [hv x, hq, hr, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, z0, H1, H2, H3, H1v, H3v, H1n, H2n, H3n, c1, c2, c3, c4, c5, c6, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0 at *
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize (f + g * x) ^ ((n' : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eT1 : a + c * x ^ 2 = Y1 at *
  have hbc : c * d ^ 2 ≠ 0 := fun h => mul_ne_zero c4 (pow_ne_zero 2 c5) (by linear_combination c3 - h)
  have hb0 := left_ne_zero_of_mul hbc
  have hc0 := (pow_ne_zero_iff two_ne_zero).1 (right_ne_zero_of_mul hbc)
  obtain ⟨T, rfl⟩ : ∃ T, c = T * e ^ 2 := ⟨c / e ^ 2, by field_simp⟩
  have hT := left_ne_zero_of_mul hb0
  obtain rfl : a = -T * d ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 c5)
    linear_combination c3
  field_simp
  subst eT0 eT1
  ring

theorem rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_09Rule055TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨n', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnn : ¬ (n' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hfn : Heads.IsPolynomialFunction (⟨fun v => (f + g * v) ^ (n' : ℤ), fun _ => True⟩ : PartialFunction 𝕜) :=
    ⟨(Polynomial.C f + Polynomial.C g * Polynomial.X) ^ n', fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]⟩⟩
  obtain ⟨q, r, r1, hq, hr, hv⟩ := division_quadratic hQ hR hfn (a) (0) (c)
      (g := ⟨fun v => a + c * v ^ 2, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H3n⟩
  have hk := coeff_linear hC (f := ⟨fun v => r + r1 * v, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hk
  have p1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜)) (r := (f + g * x) ^ ((n' : ℤ))) ((n' : ℤ)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H3 H3n H3v
  have p2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜) + -1) (r := ((f + g * x) ^ ((n' : ℤ)) * ((f + g * x))⁻¹)) ((n' : ℤ) + (-1)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + c * x ^ 2) (e := p + -1) (r := P.pow (a + c * x ^ 2) p * ((a + c * x ^ 2))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * (((d + e * x)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, hk, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((n' : ℤ)) H2n
  simp only [hv x, hq, hr, hk, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, z0, H1, H2, H3, H1v, H3v, H1n, H2n, H3n, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0 at *
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize (f + g * x) ^ ((n' : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eT1 : a + c * x ^ 2 = Y1 at *
  generalize eD0 : p + 1 = D0 at *
  field_simp
  subst eT0 eT1 eD0
  ring

theorem rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_09Rule080TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
 :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  have hcd : ∀ t, ConditionHoldsWithPowers I P env (.defined t) = DefinedWithPowers I P env t := fun _ => rfl
  simp only [rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, hcd] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have hm : "x" ∉ (Expr.args [.var "d", .var "e", .var "m", .var "f", .var "g", .var "n", .var "a", .var "c", .var "p"]).varList := by decide
  have p1 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * ((f + g * x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + c * x ^ 2) (e := p + -1) (r := P.pow (a + c * x ^ 2) p * ((a + c * x ^ 2))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x) (e := -1 * m) (r := (P.pow (d + e * x) m)⁻¹) (-1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x) (e := -1 * m + -1) (r := (P.pow (d + e * x) m)⁻¹ * ((d + e * x))⁻¹) (-1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, H1, H2, H3, H1v, H2v, H3v, H1n, H2n, H3n, hm, false_imp_iff, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0 at *
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eT1 : f + g * x = Y1 at *
  generalize eT2 : a + c * x ^ 2 = Y2 at *
  generalize eD0 : p + 1 = D0 at *
  field_simp
  subst eT0 eT1 eT2 eD0
  ring

theorem rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨n', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnn : ¬ (n' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hfn : Heads.IsPolynomialFunction (⟨fun v => (f + g * v) ^ (n' : ℤ), fun _ => True⟩ : PartialFunction 𝕜) :=
    ⟨(Polynomial.C f + Polynomial.C g * Polynomial.X) ^ n', fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]⟩⟩
  obtain ⟨q, r, r1, hq, hr, hv⟩ := division_quadratic hQ hR hfn (a) (0) (c)
      (g := ⟨fun v => a + c * v ^ 2, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H3n⟩
  have hk := coeff_linear hC (f := ⟨fun v => r + r1 * v, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hk
  have p1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜)) (r := (f + g * x) ^ ((n' : ℤ))) ((n' : ℤ)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H3 H3n H3v
  have p2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜) + -1) (r := ((f + g * x) ^ ((n' : ℤ)) * ((f + g * x))⁻¹)) ((n' : ℤ) + (-1)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + c * x ^ 2) (e := p + -1) (r := P.pow (a + c * x ^ 2) p * ((a + c * x ^ 2))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, hk, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((n' : ℤ)) H2n
  simp only [hv x, hq, hr, hk, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, z0, H1, H2, H3, H1v, H3v, H1n, H2n, H3n, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0 at *
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize (f + g * x) ^ ((n' : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eT1 : a + c * x ^ 2 = Y1 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_09Rule082TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction.body rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction.result rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4⟩ := hc
  obtain ⟨n', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnn : ¬ (n' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hfn : Heads.IsPolynomialFunction (⟨fun v => (f + g * v) ^ (n' : ℤ), fun _ => True⟩ : PartialFunction 𝕜) :=
    ⟨(Polynomial.C f + Polynomial.C g * Polynomial.X) ^ n', fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]⟩⟩
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hfn (d) (e)
      (g := ⟨fun v => d + e * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv
  have p1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜)) (r := (f + g * x) ^ ((n' : ℤ))) ((n' : ℤ)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H3 H3n H3v
  have p2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜) + -1) (r := ((f + g * x) ^ ((n' : ℤ)) * ((f + g * x))⁻¹)) ((n' : ℤ) + (-1)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + c * x ^ 2) (e := p + -1) (r := P.pow (a + c * x ^ 2) p * ((a + c * x ^ 2))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c * x ^ 2)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c * x ^ 2) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((n' : ℤ)) H2n
  simp only [hv x, hq, hr, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, z0, H1, H2, H3, H1v, H3v, H1n, H2n, H3n, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0 at *
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize (f + g * x) ^ ((n' : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eT1 : a + c * x ^ 2 = Y1 at *
  generalize eD0 : m + 1 = D0 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_01_02_09Rule083TwoLinearPowersTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
