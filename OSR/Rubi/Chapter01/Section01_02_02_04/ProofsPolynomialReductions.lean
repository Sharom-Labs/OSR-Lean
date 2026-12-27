module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRule104
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules017To103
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

/-! # Rubi section 1.2.2.4: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
 :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.body rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.result rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  have hcd : ∀ t, ConditionHoldsWithPowers I P env (.defined t) = DefinedWithPowers I P env t := fun _ => rfl
  simp only [rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, hcd] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have hm : "x" ∉ (Expr.args [.var "m", .var "d", .var "e", .var "q", .var "a", .var "b", .var "c", .var "p"]).varList := by decide
  have p1 := L.shift (v := x) (e := m + -1) (r := P.pow (x) m * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := x) (e := -1 * m) (r := (P.pow (x) m)⁻¹) (-1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := x) (e := -1 * m + -1) (r := (P.pow (x) m)⁻¹ * ((x))⁻¹) (-1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := x) (e := 2 + -1 * m) (r := (P.pow (x) m)⁻¹ * ((x)) ^ 2) (-1) ((2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := x) (e := 2 + -1 * m + -1) (r := (P.pow (x) m)⁻¹ * (x)) (-1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, H1, H2, H3, H1v, H2v, H3v, H1n, H2n, H3n, hm, false_imp_iff, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (x) m = X0 at *
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X2 at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eT1 : a + b * x ^ 2 + c * x ^ 4 = Y1 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eT0 eT1 eD0 eD1
  ring

theorem rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_04Rule104XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.body rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.result rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨p', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnp : ¬ (p' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnp, false_imp_iff, forall_const, exists_const, true_and, and_true]
  obtain ⟨q0, r0, hq0, hr0, hv0⟩ := division_even_linear hQ hR
      (f := ⟨fun v => (a + b * v ^ 2 + c * v ^ 4) ^ (p' : ℤ), fun _ => True⟩) (p := (Polynomial.C a + Polynomial.C b * Polynomial.X ^ 1 + Polynomial.C c * Polynomial.X ^ 2) ^ p')
      (fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]; ring⟩) (d) (e)
      (g := ⟨fun v => d + e * v ^ 2, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H2n⟩
  have hk0 := coefficient_head_of_add_mul_sq hC (f := ⟨fun v => r0, fun _ => True⟩) (r0 := r0) (r2 := 0) fun _ => ⟨trivial, by ring⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq0 hr0 hv0 hk0
  have p1 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (p' : 𝕜)) (r := (a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ))) ((p' : ℤ)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v
  have p2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * ((f * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (p' : 𝕜) + -1) (r := ((a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ)) * ((a + b * x ^ 2 + c * x ^ 4))⁻¹)) ((p' : ℤ) + (-1)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * ((f * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := f * x) (e := m + -1 * 1 + -1) (r := P.pow (f * x) m * (((f * x)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq0, hr0, hk0, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((p' : ℤ)) H3n
  simp only [hv0 x, hq0, hr0, hk0, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, z0, H1, H2, H3, H1v, H2v, H1n, H2n, H3n, H1r, H1l, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (f * x) m = X0 at *
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ)) = Z0 at *
  generalize q0 x = Q0 at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : q + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_04Rule017XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.conditions rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.body rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.result rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨p', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnp : ¬ (p' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnp, false_imp_iff, forall_const, exists_const, true_and, and_true]
  obtain ⟨q0, r0, hq0, hr0, hv0⟩ := division_even_linear hQ hR
      (f := ⟨fun v => (a + c * v ^ 4) ^ (p' : ℤ), fun _ => True⟩) (p := (Polynomial.C a + Polynomial.C c * Polynomial.X ^ 2) ^ p')
      (fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]; ring⟩) (d) (e)
      (g := ⟨fun v => d + e * v ^ 2, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H2n⟩
  have hk0 := coefficient_head_of_add_mul_sq hC (f := ⟨fun v => r0, fun _ => True⟩) (r0 := r0) (r2 := 0) fun _ => ⟨trivial, by ring⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq0 hr0 hv0 hk0
  have p1 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (p' : 𝕜)) (r := (a + c * x ^ 4) ^ ((p' : ℤ))) ((p' : ℤ)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v
  have p2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * ((f * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (p' : 𝕜) + -1) (r := ((a + c * x ^ 4) ^ ((p' : ℤ)) * ((a + c * x ^ 4))⁻¹)) ((p' : ℤ) + (-1)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * ((f * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := f * x) (e := m + -1 * 1 + -1) (r := P.pow (f * x) m * (((f * x)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq0, hr0, hk0, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((p' : ℤ)) H3n
  simp only [hv0 x, hq0, hr0, hk0, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, z0, H1, H2, H3, H1v, H2v, H1n, H2n, H3n, H1r, H1l, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (f * x) m = X0 at *
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize (a + c * x ^ 4) ^ ((p' : ℤ)) = Z0 at *
  generalize q0 x = Q0 at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : q + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_04Rule018XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.body rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.result rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨p', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnp : ¬ (p' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnp, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hf0n : Heads.IsPolynomialFunction (⟨fun v => (a + b * v ^ 2 + c * v ^ 4) ^ (p' : ℤ), fun _ => True⟩ : PartialFunction 𝕜) :=
    ⟨(Polynomial.C a + Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X ^ 4) ^ p', fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]⟩⟩
  obtain ⟨q0, r0, hq0, hr0, hv0⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hf0n (0) (f)
      (g := ⟨fun v => f * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq0 hr0 hv0
  have p1 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (p' : 𝕜)) (r := (a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ))) ((p' : ℤ)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v
  have p2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * ((f * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (p' : 𝕜) + -1) (r := ((a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ)) * ((a + b * x ^ 2 + c * x ^ 4))⁻¹)) ((p' : ℤ) + (-1)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := f * x) (e := m + 2) (r := P.pow (f * x) m * ((f * x)) ^ 2) (1) ((2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := f * x) (e := m + 2 + -1) (r := P.pow (f * x) m * (f * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq0, hr0, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((p' : ℤ)) H3n
  simp only [hv0 x, hq0, hr0, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, z0, H1, H2, H3, H1v, H2v, H1n, H2n, H3n, H1r, H1l, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (f * x) m = X0 at *
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ ((p' : ℤ)) = Z0 at *
  generalize q0 x = Q0 at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : m + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_04Rule019XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.conditions rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.body rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.result rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨p', rfl⟩ := exists_natCast_eq_of_int_of_neg_one_lt LP c1 c2
  have hnp : ¬ (p' : ℤ) < 0 := by omega
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  simp only [toInt_natCast, Option.some.injEq, exists_eq_left', hnp, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hf0n : Heads.IsPolynomialFunction (⟨fun v => (a + c * v ^ 4) ^ (p' : ℤ), fun _ => True⟩ : PartialFunction 𝕜) :=
    ⟨(Polynomial.C a + Polynomial.C c * Polynomial.X ^ 4) ^ p', fun v => ⟨trivial, by simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_natCast]⟩⟩
  obtain ⟨q0, r0, hq0, hr0, hv0⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hf0n (0) (f)
      (g := ⟨fun v => f * v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq0 hr0 hv0
  have p1 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (p' : 𝕜)) (r := (a + c * x ^ 4) ^ ((p' : ℤ))) ((p' : ℤ)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H2 H2n H2v
  have p2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * ((f * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q * ((d + e * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (p' : 𝕜) + -1) (r := ((a + c * x ^ 4) ^ ((p' : ℤ)) * ((a + c * x ^ 4))⁻¹)) ((p' : ℤ) + (-1)) H3n
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := d + e * x ^ 2) (e := q + 1) (r := P.pow (d + e * x ^ 2) q * (d + e * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := d + e * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x ^ 2) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.shift (v := f * x) (e := m + 2) (r := P.pow (f * x) m * ((f * x)) ^ 2) (1) ((2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.shift (v := f * x) (e := m + 2 + -1) (r := P.pow (f * x) m * (f * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq0, hr0, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((p' : ℤ)) H3n
  simp only [hv0 x, hq0, hr0, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, z0, H1, H2, H3, H1v, H2v, H1n, H2n, H3n, H1r, H1l, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (f * x) m = X0 at *
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize (a + c * x ^ 4) ^ ((p' : ℤ)) = Z0 at *
  generalize q0 x = Q0 at *
  generalize eT0 : d + e * x ^ 2 = Y0 at *
  generalize eD0 : m + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_04Rule020XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
