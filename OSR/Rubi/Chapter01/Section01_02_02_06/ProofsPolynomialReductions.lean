module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_06.StatedRules001To007AndUnreleasedRules007To009AndVersion4_16Rule003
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

/-! # Rubi section 1.2.2.6: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.body rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.result rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, ⟨s1, h1⟩, c4, c5, c6⟩ := hc
  obtain ⟨k, rfl⟩ := even_natural LP c1 c2
  have hnn : ¬ 2 * (k : ℤ) < 0 := by omega
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  simp only [toInt_two_mul, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, r2, hq, hr, hv⟩ := division_even hQ hR
      (f := ⟨fun v => v ^ (2 * (k : ℤ)) * I.ext.fn "Pq" [v ^ 2], fun _ => True⟩) (p := Polynomial.X ^ k * hf.choose)
      (fun v => ⟨trivial, by
        rw [Polynomial.eval_mul, ← (hf.choose_spec _).2, Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul]
        norm_cast⟩) (a) (b) (c)
      (g := ⟨fun v => a + b * v ^ 2 + c * v ^ 4, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H2n⟩
  have hk := coefficient_head_of_add_mul_sq hC (f := ⟨fun v => r + r2 * v ^ 2, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hk hdf
  have hz : x ^ (2 * (k : ℤ)) = (x ^ (k : ℤ)) ^ 2 := by rw [zpow_mul', zpow_ofNat]
  have hvx : I.ext.fn "Pq" [x ^ 2] =
      (q x * (a + b * x ^ 2 + c * x ^ 4) + (r + r2 * x ^ 2)) * ((x ^ (k : ℤ)) ^ 2)⁻¹ := by
    rw [← hv x, hz]
    field_simp
  have p1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k : 𝕜)) (r := ((x) ^ ((k : ℤ))) ^ 2) ((2) * ((k : ℤ))) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) ((k : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H2 H2n H2v
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k : 𝕜) + -1) (r := (((x) ^ ((k : ℤ))) ^ 2 * ((x))⁻¹)) ((2) * ((k : ℤ)) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) ((k : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, hk, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((k : ℤ)) H1n
  simp only [hvx, hdf, hq, hr, hk, L.pow.pow_two, p1, p2, p3, p4, p5, z0, H1, H2, H2v, H1n, H2n, c1, c2, c4, c5, c6, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X0 at *
  generalize (x) ^ ((k : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : a + b * x ^ 2 + c * x ^ 4 = Y0 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eT0 eD0 eD1
  ring

theorem rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_06Rule005XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction.body rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction.result rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩⟩ := hc
  obtain ⟨⟨hf0, H1⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c3
  have p1 := L.shift (v := d * x) (e := m + -1) (r := P.pow (d * x) m * ((d * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d * x) (e := m + 2 * (N : 𝕜) + -1 * 3) (r := P.pow (d * x) m * (((d * x) ^ ((N : ℤ))) ^ 2 * (((d * x)) ^ 3)⁻¹)) (1) ((2) * ((N : ℤ)) + (-3)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (d * x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := d * x) (e := m + 2 * (N : 𝕜) + -1 * 3 + -1) (r := P.pow (d * x) m * (((d * x) ^ ((N : ℤ))) ^ 2 * (((d * x)) ^ 4)⁻¹)) (1) ((2) * ((N : ℤ)) + (-4)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (d * x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (N : 𝕜) + -1 * 3) (r := (((d) ^ ((N : ℤ))) ^ 2 * (((d)) ^ 3)⁻¹)) ((2) * ((N : ℤ)) + (-3)) H1l
      (by push_cast; ring) (by simp only [zpow_add₀ H1l, zpow_mul' (d) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜)) (r := ((x) ^ ((N : ℤ))) ^ 2) ((2) * ((N : ℤ))) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) + -1) (r := (((x) ^ ((N : ℤ))) ^ 2 * ((x))⁻¹)) ((2) * ((N : ℤ)) + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * ((N : 𝕜) + -1 * 2)) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 4)⁻¹)) ((2) * ((N : ℤ)) + (-4)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * ((N : 𝕜) + -1 * 2) + -1) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 5)⁻¹)) ((2) * ((N : ℤ)) + (-5)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * ((N : 𝕜) + -1 * 1)) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 2)⁻¹)) ((2) * ((N : ℤ)) + (-2)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * ((N : 𝕜) + -1 * 1) + -1) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 3)⁻¹)) ((2) * ((N : ℤ)) + (-3)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have m0 := mul_zpow d x ((N : ℤ))
  have z0 := zpow_ne_zero ((N : ℤ)) H1l
  have z1 := zpow_ne_zero ((N : ℤ)) H1r
  simp only [hdf, hN, hK, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, m0, z0, z1, H1, H2, H1v, H2v, H1n, H2n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d * x) m = X0 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize (d) ^ ((N : ℤ)) = Z0 at *
  generalize (x) ^ ((N : ℤ)) = Z1 at *
  generalize I.ext.fn "Px" [x ^ 2] = Q at *
  generalize eT0 : a + b * x ^ 2 + c * x ^ 4 = Y0 at *
  generalize eD0 : m + 4 * p + 2 * (N : 𝕜) + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_06Rule007PolynomialInXSquaredTimesXPowerTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.body rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.result rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨c1, c2, ⟨s1, h1⟩, c4, c5, c6⟩ := hc
  obtain ⟨k, rfl⟩ := even_natural LP c1 c2
  have hnn : ¬ 2 * (k : ℤ) < 0 := by omega
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  simp only [toInt_two_mul, Option.some.injEq, exists_eq_left', hnn, false_imp_iff, forall_const, exists_const, true_and, and_true]
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, r2, hq, hr, hv⟩ := division_even hQ hR
      (f := ⟨fun v => v ^ (2 * (k : ℤ)) * I.ext.fn "Pq" [v ^ 2], fun _ => True⟩) (p := Polynomial.X ^ k * hf.choose)
      (fun v => ⟨trivial, by
        rw [Polynomial.eval_mul, ← (hf.choose_spec _).2, Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul]
        norm_cast⟩) (a) (b) (c)
      (g := ⟨fun v => a + b * v ^ 2 + c * v ^ 4, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H2n⟩
  have hk := coefficient_head_of_add_mul_sq hC (f := ⟨fun v => r + r2 * v ^ 2, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hk hdf
  have hz : x ^ (2 * (k : ℤ)) = (x ^ (k : ℤ)) ^ 2 := by rw [zpow_mul', zpow_ofNat]
  have hvx : I.ext.fn "Pq" [x ^ 2] =
      (q x * (a + b * x ^ 2 + c * x ^ 4) + (r + r2 * x ^ 2)) * ((x ^ (k : ℤ)) ^ 2)⁻¹ := by
    rw [← hv x, hz]
    field_simp
  have p1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k : 𝕜)) (r := ((x) ^ ((k : ℤ))) ^ 2) ((2) * ((k : ℤ))) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) ((k : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H2 H2n H2v
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k : 𝕜) + -1) (r := (((x) ^ ((k : ℤ))) ^ 2 * ((x))⁻¹)) ((2) * ((k : ℤ)) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_mul' (x) (2) ((k : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, hk, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((k : ℤ)) H1n
  simp only [hvx, hdf, hq, hr, hk, L.pow.pow_two, p1, p2, p3, p4, p5, z0, H1, H2, H2v, H1n, H2n, c1, c2, c4, c5, c6, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X0 at *
  generalize (x) ^ ((k : ℤ)) = Z0 at *
  generalize q x = Q at *
  generalize eT0 : a + b * x ^ 2 + c * x ^ 4 = Y0 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eT0 eD0 eD1
  ring

theorem rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_06UnreleasedRule007XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
