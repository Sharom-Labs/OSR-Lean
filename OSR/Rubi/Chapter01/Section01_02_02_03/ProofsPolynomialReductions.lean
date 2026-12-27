module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To027OfQuadraticBinomialPowerTimesOrOverQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules007To059
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialConstantTerm
import OSR.Toolkit.PolynomialEvenDivision
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.2.3: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.conditions rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.body rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.result rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4⟩ := hc
  obtain ⟨p', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnp : ¬ (p' : ℤ) < 0 := by omega
  obtain ⟨H1, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnp, false_imp_iff, forall_const, exists_const, true_and, and_true]
  obtain ⟨q0, r0, hq0, hr0, hv0⟩ := division_even_linear hQ hR
      (f := ⟨fun v => (a + c * v ^ 4) ^ (p' : ℤ), fun _ => True⟩) (p := (Polynomial.C a + Polynomial.C c * Polynomial.X ^ 2) ^ p')
      (fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]; ring⟩) (d) (e)
      (g := ⟨fun v => d + e * v ^ 2, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  have hk0 := coefficient_head_of_add_mul_sq hC (f := ⟨fun v => r0, fun _ => True⟩) (r0 := r0) (r2 := 0) fun _ => ⟨trivial, by ring⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq0 hr0 hv0 hk0
  have p1 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (p' : 𝕜)) (r := (a + c * x ^ 4) ^ ((p' : ℤ))) ((p' : ℤ)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v
  have p2 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (p' : 𝕜) + -1) (r := ((a + c * x ^ 4) ^ ((p' : ℤ)) * ((a + c * x ^ 4))⁻¹)) ((p' : ℤ) + (-1)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq0, hr0, hk0, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((p' : ℤ)) H2n
  simp only [hv0 x, hq0, hr0, hk0, L.pow.pow_two, p1, p2, p3, p4, p5, z0, H1, H2, H1v, H1n, H2n, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x ^ 2) q = X0 at *
  generalize (a + c * x ^ 4) ^ ((p' : ℤ)) = Z0 at *
  generalize q0 x = Q0 at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : q + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_03Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
 :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.conditions (undefinedAtZerosOf rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.body rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.excluded) rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.result rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, undefinedAtZerosOf, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, ⟨p', rfl⟩⟩ := hc
  obtain ⟨⟨H1, H2⟩, hx0⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have p1 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (p' : 𝕜)) (r := (a + b * x ^ 2 + c * x ^ 4) ^ (p')) (p') H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v
  have p2 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (p' : 𝕜) + -1) (r := ((a + b * x ^ 2 + c * x ^ 4) ^ (p') * ((a + b * x ^ 2 + c * x ^ 4))⁻¹)) (p' + (-1)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := c) (e := (p' : 𝕜)) (r := (c) ^ (p')) (p') c3
      (by push_cast; ring) (by simp only [zpow_add₀ c3, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (p' : 𝕜) + -1 * 1) (r := (((x) ^ (p')) ^ 4 * ((x))⁻¹)) ((4) * (p') + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (4) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (p' : 𝕜) + -1 * 1 + -1) (r := (((x) ^ (p')) ^ 4 * (((x)) ^ 2)⁻¹)) ((4) * (p') + (-2)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (4) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (p' : 𝕜) + -1 * 2) (r := (((x) ^ (p')) ^ 4 * (((x)) ^ 2)⁻¹)) ((4) * (p') + (-2)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (4) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (p' : 𝕜) + -1 * 2 + -1) (r := (((x) ^ (p')) ^ 4 * (((x)) ^ 3)⁻¹)) ((4) * (p') + (-3)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (4) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (p' : 𝕜)) (r := ((x) ^ (p')) ^ 4) ((4) * (p')) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (4) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (p' : 𝕜) + -1) (r := (((x) ^ (p')) ^ 4 * ((x))⁻¹)) ((4) * (p') + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (4) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have z0 := zpow_ne_zero (p') H2n
  have z1 := zpow_ne_zero (p') c3
  have z2 := zpow_ne_zero (p') hx0
  simp only [hx0, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, z0, z1, z2, H1, H2, H1v, H1n, H2n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x ^ 2) q = X0 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ (p') = Z0 at *
  generalize (c) ^ (p') = Z1 at *
  generalize (x) ^ (p') = Z2 at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : 4 * (p' : 𝕜) + 2 * q + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
 :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.conditions (undefinedAtZerosOf rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.body rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.excluded) rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.result rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, undefinedAtZerosOf, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, ⟨p', rfl⟩⟩ := hc
  obtain ⟨⟨H1, H2⟩, hx0⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have p1 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (p' : 𝕜)) (r := (a + c * x ^ 4) ^ (p')) (p') H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v
  have p2 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (p' : 𝕜) + -1) (r := ((a + c * x ^ 4) ^ (p') * ((a + c * x ^ 4))⁻¹)) (p' + (-1)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := c) (e := (p' : 𝕜)) (r := (c) ^ (p')) (p') c3
      (by push_cast; ring) (by simp only [zpow_add₀ c3, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (p' : 𝕜) + -1 * 1) (r := (((x) ^ (p')) ^ 4 * ((x))⁻¹)) ((4) * (p') + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (4) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (p' : 𝕜) + -1 * 1 + -1) (r := (((x) ^ (p')) ^ 4 * (((x)) ^ 2)⁻¹)) ((4) * (p') + (-2)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (4) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (p' : 𝕜) + -1 * 2) (r := (((x) ^ (p')) ^ 4 * (((x)) ^ 2)⁻¹)) ((4) * (p') + (-2)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (4) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (p' : 𝕜) + -1 * 2 + -1) (r := (((x) ^ (p')) ^ 4 * (((x)) ^ 3)⁻¹)) ((4) * (p') + (-3)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (4) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (p' : 𝕜)) (r := ((x) ^ (p')) ^ 4) ((4) * (p')) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (4) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.pow_eq_of_zpow_eq (v := x) (e := 4 * (p' : 𝕜) + -1) (r := (((x) ^ (p')) ^ 4 * ((x))⁻¹)) ((4) * (p') + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (4) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have z0 := zpow_ne_zero (p') H2n
  have z1 := zpow_ne_zero (p') c3
  have z2 := zpow_ne_zero (p') hx0
  simp only [hx0, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, z0, z1, z2, H1, H2, H1v, H1n, H2n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x ^ 2) q = X0 at *
  generalize (a + c * x ^ 4) ^ (p') = Z0 at *
  generalize (c) ^ (p') = Z1 at *
  generalize (x) ^ (p') = Z2 at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : 4 * (p' : 𝕜) + 2 * q + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

theorem rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.body rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.result rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨q', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnq : ¬ (q' : ℤ) < 0 := by omega
  obtain ⟨H1, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnq, false_imp_iff, forall_const, exists_const, true_and, and_true]
  obtain ⟨q0, r0, r02, hq0, hr0, hv0⟩ := division_even hQ hR
      (f := ⟨fun v => (d + e * v ^ 2) ^ (q' : ℤ), fun _ => True⟩) (p := (Polynomial.C d + Polynomial.C e * Polynomial.X ^ 1) ^ q')
      (fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]; ring⟩) (a) (b) (c)
      (g := ⟨fun v => a + b * v ^ 2 + c * v ^ 4, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H2n⟩
  have hk0 := coefficient_head_of_add_mul_sq hC (f := ⟨fun v => r0 + r02 * v ^ 2, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq0 hr0 hv0 hk0
  have p1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (q' : 𝕜)) (r := (d + e * x ^ 2) ^ ((q' : ℤ))) ((q' : ℤ)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H2 H2n H2v
  have p2 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (q' : 𝕜) + -1) (r := ((d + e * x ^ 2) ^ ((q' : ℤ)) * ((d + e * x ^ 2))⁻¹)) ((q' : ℤ) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq0, hr0, hk0, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((q' : ℤ)) H1n
  simp only [hv0 x, hq0, hr0, hk0, L.pow.pow_two, p1, p2, p3, p4, p5, z0, H1, H2, H2v, H1n, H2n, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X0 at *
  generalize (d + e * x ^ 2) ^ ((q' : ℤ)) = Z0 at *
  generalize q0 x = Q0 at *
  generalize eT0 : a + b * x ^ 2 + c * x ^ 4 = Y0 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eT0 eD0 eD1
  ring

theorem rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_03Rule059QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.body rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.result rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4⟩ := hc
  obtain ⟨p', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnp : ¬ (p' : ℤ) < 0 := by omega
  obtain ⟨H1, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnp, false_imp_iff, forall_const, exists_const, true_and, and_true]
  obtain ⟨q0, hq, hv⟩ := exists_polynomialQuotient_by_sq hQ (p := (Polynomial.C a + Polynomial.C b * Polynomial.X ^ 1 + Polynomial.C c * Polynomial.X ^ 2) ^ p' - Polynomial.C (a ^ p'))
      (f := ⟨fun v => (a + b * v ^ 2 + c * v ^ 4) ^ (p' : ℤ) + -1 * a ^ (p' : ℤ), fun _ => True⟩)
      (fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub, zpow_natCast]; ring⟩)
      (by simp) (g := ⟨fun v => v ^ 2, fun _ => True⟩) fun v => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialCoefficient] at hq hv
  have hv1 : (a + b * x ^ 2 + c * x ^ 4) ^ (p' : ℤ) = q0 x * x ^ 2 + a ^ (p' : ℤ) := by linear_combination hv x
  have p1 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (p' : 𝕜)) (r := (a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ))) ((p' : ℤ)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v
  have p2 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (p' : 𝕜) + -1) (r := ((a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ)) * ((a + b * x ^ 2 + c * x ^ 4))⁻¹)) ((p' : ℤ) + (-1)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := a) (e := (p' : 𝕜)) (r := (a) ^ ((p' : ℤ))) ((p' : ℤ)) c4
      (by push_cast; ring) (by simp only [zpow_add₀ c4, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((p' : ℤ)) H2n
  have z1 := zpow_ne_zero ((p' : ℤ)) c4
  simp only [hv1, hq, L.pow.pow_two, p1, p2, p3, p4, p5, p6, z0, z1, H1, H2, H1v, H1n, H2n, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x ^ 2) q = X0 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ)) = Z0 at *
  generalize (a) ^ ((p' : ℤ)) = Z1 at *
  generalize q0 x = Q at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  field_simp
  subst eT0
  ring

theorem rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_03Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.conditions rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.body rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.result rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4⟩ := hc
  obtain ⟨p', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnp : ¬ (p' : ℤ) < 0 := by omega
  obtain ⟨H1, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnp, false_imp_iff, forall_const, exists_const, true_and, and_true]
  obtain ⟨q0, hq, hv⟩ := exists_polynomialQuotient_by_sq hQ (p := (Polynomial.C a + Polynomial.C c * Polynomial.X ^ 2) ^ p' - Polynomial.C (a ^ p'))
      (f := ⟨fun v => (a + c * v ^ 4) ^ (p' : ℤ) + -1 * a ^ (p' : ℤ), fun _ => True⟩)
      (fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub, zpow_natCast]; ring⟩)
      (by simp) (g := ⟨fun v => v ^ 2, fun _ => True⟩) fun v => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialCoefficient] at hq hv
  have hv1 : (a + c * x ^ 4) ^ (p' : ℤ) = q0 x * x ^ 2 + a ^ (p' : ℤ) := by linear_combination hv x
  have p1 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (p' : 𝕜)) (r := (a + c * x ^ 4) ^ ((p' : ℤ))) ((p' : ℤ)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v
  have p2 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (p' : 𝕜) + -1) (r := ((a + c * x ^ 4) ^ ((p' : ℤ)) * ((a + c * x ^ 4))⁻¹)) ((p' : ℤ) + (-1)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := a) (e := (p' : 𝕜)) (r := (a) ^ ((p' : ℤ))) ((p' : ℤ)) c4
      (by push_cast; ring) (by simp only [zpow_add₀ c4, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((p' : ℤ)) H2n
  have z1 := zpow_ne_zero ((p' : ℤ)) c4
  simp only [hv1, hq, L.pow.pow_two, p1, p2, p3, p4, p5, p6, z0, z1, H1, H2, H1v, H1n, H2n, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x ^ 2) q = X0 at *
  generalize (a + c * x ^ 4) ^ ((p' : ℤ)) = Z0 at *
  generalize (a) ^ ((p' : ℤ)) = Z1 at *
  generalize q0 x = Q at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  field_simp
  subst eT0
  ring

theorem rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_03Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.body rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.result rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4⟩ := hc
  obtain ⟨p', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnp : ¬ (p' : ℤ) < 0 := by omega
  obtain ⟨H1, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnp, false_imp_iff, forall_const, exists_const, true_and, and_true]
  obtain ⟨q0, r0, hq0, hr0, hv0⟩ := division_even_linear hQ hR
      (f := ⟨fun v => (a + b * v ^ 2 + c * v ^ 4) ^ (p' : ℤ), fun _ => True⟩) (p := (Polynomial.C a + Polynomial.C b * Polynomial.X ^ 1 + Polynomial.C c * Polynomial.X ^ 2) ^ p')
      (fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]; ring⟩) (d) (e)
      (g := ⟨fun v => d + e * v ^ 2, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  have hk0 := coefficient_head_of_add_mul_sq hC (f := ⟨fun v => r0, fun _ => True⟩) (r0 := r0) (r2 := 0) fun _ => ⟨trivial, by ring⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq0 hr0 hv0 hk0
  have p1 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (p' : 𝕜)) (r := (a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ))) ((p' : ℤ)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v
  have p2 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (p' : 𝕜) + -1) (r := ((a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ)) * ((a + b * x ^ 2 + c * x ^ 4))⁻¹)) ((p' : ℤ) + (-1)) H2n
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq0, hr0, hk0, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((p' : ℤ)) H2n
  simp only [hv0 x, hq0, hr0, hk0, L.pow.pow_two, p1, p2, p3, p4, p5, z0, H1, H2, H1v, H1n, H2n, c1, c2, c3, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x ^ 2) q = X0 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ)) = Z0 at *
  generalize q0 x = Q0 at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : q + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_03Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
