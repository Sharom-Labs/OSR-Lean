module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules013To115
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules027To087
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

/-! # Rubi section 1.2.1.3: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction.body rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction.result rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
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
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((n' : ℤ)) H2n
  simp only [hv x, hq, hr, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, z0, H1, H2, H3, H1v, H3v, H1n, H2n, H3n, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize (f + g * x) ^ ((n' : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eT1 : a + b * x + c * x ^ 2 = Y1 at *
  generalize eD0 : m + 1 = D0 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction.heads rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction.heads rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_03Rule115TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.body rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.result rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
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
  have hfn : Heads.IsPolynomialFunction (⟨fun v => (a + b * v + c * v ^ 2) ^ (p' : ℤ), fun _ => True⟩ : PartialFunction 𝕜) :=
    ⟨(Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2) ^ p', fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]⟩⟩
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hfn (d) (e)
      (g := ⟨fun v => d + e * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv
  have p1 := L.pow_eq_of_zpow_eq (v := a + b * x + c * x ^ 2) (e := (p' : 𝕜)) (r := (a + b * x + c * x ^ 2) ^ ((p' : ℤ))) ((p' : ℤ)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v
  have p2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * ((f + g * x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := a + b * x + c * x ^ 2) (e := (p' : 𝕜) + -1) (r := ((a + b * x + c * x ^ 2) ^ ((p' : ℤ)) * ((a + b * x + c * x ^ 2))⁻¹)) ((p' : ℤ) + (-1)) H3n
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
  generalize (a + b * x + c * x ^ 2) ^ ((p' : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eT1 : f + g * x = Y1 at *
  generalize eD0 : m + 1 = D0 at *
  generalize eD1 : e * f + -1 * d * g = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.heads rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.heads rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_03Rule013TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction.body rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction.result rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc
  obtain ⟨n', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnn : ¬ (n' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have hnz : ∃ v, a * e + c * d * v ≠ 0 := by
    by_contra h
    push Not at h
    have h0 := h 0
    have h1 := h 1
    have h2 : c = 0 := by
      have : c * d = 0 := by linear_combination h1 - h0
      exact (mul_eq_zero.1 this).resolve_right c7
    subst h2
    have h3 : a = 0 := by
      have : a * e = 0 := by linear_combination h0
      exact (mul_eq_zero.1 this).resolve_right c4
    subst h3
    have h4 : b = 0 := by
      have : b * (d * e) = 0 := by linear_combination -c3
      exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero c7 c4)
    subst h4
    exact c6 (by ring)
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hfn : Heads.IsPolynomialFunction (⟨fun v => (f + g * v) ^ (n' : ℤ), fun _ => True⟩ : PartialFunction 𝕜) :=
    ⟨(Polynomial.C f + Polynomial.C g * Polynomial.X) ^ n', fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]⟩⟩
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hfn (a*e) (c*d)
      (g := ⟨fun v => a * e + c * d * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) hnz
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv
  have p1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜)) (r := (f + g * x) ^ ((n' : ℤ))) ((n' : ℤ)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H3 H3n H3v
  have p2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜) + -1) (r := ((f + g * x) ^ ((n' : ℤ)) * ((f + g * x))⁻¹)) ((n' : ℤ) + (-1)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * (((d + e * x)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((n' : ℤ)) H2n
  simp only [hv x, hq, hr, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, z0, H1, H2, H3, H1v, H3v, H1n, H2n, H3n, c1, c2, c3, c4, c5, c6, c7, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize (f + g * x) ^ ((n' : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eT1 : a + b * x + c * x ^ 2 = Y1 at *
  obtain ⟨D, rfl⟩ : ∃ D, d = D * e := ⟨d / e, by field_simp⟩
  obtain rfl : a = D * b - c * D ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 c4)
    linear_combination c3
  obtain ⟨T, rfl⟩ : ∃ T, b = T + 2 * c * D := ⟨b - 2 * c * D, by ring⟩
  have hT : T ≠ 0 := by
    rintro rfl
    exact c6 (by ring)
  have hD : (T + 2 * c * D) ^ 2 + -1 * 4 * (D * (T + 2 * c * D) - c * D ^ 2) * c = T ^ 2 := by ring
  simp only [hD]
  field_simp
  subst eT0 eT1
  ring

theorem rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction.heads rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction.heads rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_03Rule062TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.body rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.result rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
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
  obtain ⟨q, r, r1, hq, hr, hv⟩ := division_quadratic hQ hR hfn (a) (b) (c)
      (g := ⟨fun v => a + b * v + c * v ^ 2, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H3n⟩
  have hk := coeff_linear hC (f := ⟨fun v => r + r1 * v, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hk
  have p1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜)) (r := (f + g * x) ^ ((n' : ℤ))) ((n' : ℤ)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H3 H3n H3v
  have p2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜) + -1) (r := ((f + g * x) ^ ((n' : ℤ)) * ((f + g * x))⁻¹)) ((n' : ℤ) + (-1)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * (((d + e * x)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, hk, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((n' : ℤ)) H2n
  simp only [hv x, hq, hr, hk, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, z0, H1, H2, H3, H1v, H3v, H1n, H2n, H3n, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize (f + g * x) ^ ((n' : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eT1 : a + b * x + c * x ^ 2 = Y1 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.heads rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.heads rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_03Rule086TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
 :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction.body rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction.result rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  have hcd : ∀ t, ConditionHoldsWithPowers I P env (.defined t) = DefinedWithPowers I P env t := fun _ => rfl
  simp only [rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, hcd] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have hm : "x" ∉ (Expr.args [.var "d", .var "e", .var "m", .var "f", .var "g", .var "n", .var "a", .var "b", .var "c", .var "p"]).varList := by decide
  have p1 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := f + g * x) (e := n + -1) (r := P.pow (f + g * x) n * ((f + g * x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x) (e := -1 * m) (r := (P.pow (d + e * x) m)⁻¹) (-1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x) (e := -1 * m + -1) (r := (P.pow (d + e * x) m)⁻¹ * ((d + e * x))⁻¹) (-1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, H1, H2, H3, H1v, H2v, H3v, H1n, H2n, H3n, hm, false_imp_iff, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0 at *
  generalize P.pow (f + g * x) n = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eT1 : f + g * x = Y1 at *
  generalize eT2 : a + b * x + c * x ^ 2 = Y2 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eT0 eT1 eT2 eD0 eD1
  ring

theorem rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction.heads rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction.heads rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_03Rule087TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.body rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.result rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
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
  obtain ⟨q, r, r1, hq, hr, hv⟩ := division_quadratic hQ hR hfn (a) (b) (c)
      (g := ⟨fun v => a + b * v + c * v ^ 2, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H3n⟩
  have hk := coeff_linear hC (f := ⟨fun v => r + r1 * v, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hk
  have p1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜)) (r := (f + g * x) ^ ((n' : ℤ))) ((n' : ℤ)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H3 H3n H3v
  have p2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (n' : 𝕜) + -1) (r := ((f + g * x) ^ ((n' : ℤ)) * ((f + g * x))⁻¹)) ((n' : ℤ) + (-1)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, hk, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((n' : ℤ)) H2n
  simp only [hv x, hq, hr, hk, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, z0, H1, H2, H3, H1v, H3v, H1n, H2n, H3n, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize (f + g * x) ^ ((n' : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eT1 : a + b * x + c * x ^ 2 = Y1 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  field_simp
  subst eT0 eT1 eD0 eD1 eD2
  ring

theorem rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.heads rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.heads rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_01_03Rule088TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction.body rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction.result rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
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
  have p4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((n' : ℤ)) H2n
  simp only [hv x, hq, hr, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, z0, H1, H2, H3, H1v, H3v, H1n, H2n, H3n, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize (f + g * x) ^ ((n' : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eT1 : a + b * x + c * x ^ 2 = Y1 at *
  generalize eD0 : m + 1 = D0 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction.heads rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction.heads rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_03Rule089TwoLinearPowersTimesQuadraticPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
