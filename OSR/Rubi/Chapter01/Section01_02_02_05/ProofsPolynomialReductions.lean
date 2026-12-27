module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_05.StatedRules003To008AndUnreleasedRules008To010
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialEvenDivision
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.2.5: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.body rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.result rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3⟩ := hc
  obtain ⟨hf0, H1⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, r2, hq, hr, hv⟩ := division_even hQ hR
      (f := ⟨fun v => I.ext.fn "Pq" [v ^ 2], fun _ => True⟩) (p := hf.choose) (fun v => ⟨trivial, (hf.choose_spec _).2⟩) (a) (b) (c)
      (g := ⟨fun v => a + b * v ^ 2 + c * v ^ 4, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) ⟨x, H1n⟩
  have hk := coefficient_head_of_add_mul_sq hC (f := ⟨fun v => r + r2 * v ^ 2, fun _ => True⟩) fun _ => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hk hdf
  have p1 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, hk, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, hk, L.pow.pow_two, p1, p2, p3, H1, H1v, H1n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X0 at *
  generalize q x = Q at *
  generalize eT0 : a + b * x ^ 2 + c * x ^ 4 = Y0 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eT0 eD0 eD1
  ring

theorem rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05Rule007PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.conditions (undefinedAtZerosOf rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.body rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.excluded) rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.result rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, undefinedAtZerosOf, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, ⟨⟨_, e0⟩, c2⟩⟩ := hc
  obtain ⟨⟨hf0, H1⟩, hx0⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c2
  have p1 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) + -1 * 3) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 3)⁻¹)) ((2) * ((N : ℤ)) + (-3)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) + -1 * 3 + -1) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 4)⁻¹)) ((2) * ((N : ℤ)) + (-4)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) + -1 * 4) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 4)⁻¹)) ((2) * ((N : ℤ)) + (-4)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) + -1 * 4 + -1) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 5)⁻¹)) ((2) * ((N : ℤ)) + (-5)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) + -1 * 2) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 2)⁻¹)) ((2) * ((N : ℤ)) + (-2)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) + -1 * 2 + -1) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 3)⁻¹)) ((2) * ((N : ℤ)) + (-3)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜)) (r := ((x) ^ ((N : ℤ))) ^ 2) ((2) * ((N : ℤ))) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) + -1) (r := (((x) ^ ((N : ℤ))) ^ 2 * ((x))⁻¹)) ((2) * ((N : ℤ)) + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((N : ℤ)) hx0
  simp only [hdf, hx0, hN, hK, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, z0, H1, H1v, H1n, c1, c2, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X0 at *
  generalize (x) ^ ((N : ℤ)) = Z0 at *
  generalize I.ext.fn "Px" [x ^ 2] = Q at *
  generalize eT0 : a + b * x ^ 2 + c * x ^ 4 = Y0 at *
  generalize eD0 : 2 * (N : 𝕜) + 4 * p + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩⟩

theorem rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩⟩

theorem rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.conditions (undefinedAtZerosOf rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.body rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.excluded) rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.result rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, undefinedAtZerosOf, zero_div, add_zero, List.cons_append, List.nil_append] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, ⟨⟨_, e0⟩, c2⟩⟩ := hc
  obtain ⟨⟨hf0, H1⟩, hx0⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  simp only [hN, hK] at c2
  have p1 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) + -1 * 3) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 3)⁻¹)) ((2) * ((N : ℤ)) + (-3)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) + -1 * 3 + -1) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 4)⁻¹)) ((2) * ((N : ℤ)) + (-4)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) + -1 * 4) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 4)⁻¹)) ((2) * ((N : ℤ)) + (-4)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) + -1 * 4 + -1) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 5)⁻¹)) ((2) * ((N : ℤ)) + (-5)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) + -1 * 2) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 2)⁻¹)) ((2) * ((N : ℤ)) + (-2)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) + -1 * 2 + -1) (r := (((x) ^ ((N : ℤ))) ^ 2 * (((x)) ^ 3)⁻¹)) ((2) * ((N : ℤ)) + (-3)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p10 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜)) (r := ((x) ^ ((N : ℤ))) ^ 2) ((2) * ((N : ℤ))) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p11 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (N : 𝕜) + -1) (r := (((x) ^ ((N : ℤ))) ^ 2 * ((x))⁻¹)) ((2) * ((N : ℤ)) + (-1)) hx0
      (by push_cast; ring) (by simp only [zpow_add₀ hx0, zpow_mul' (x) (2) ((N : ℤ)), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((N : ℤ)) hx0
  simp only [hdf, hx0, hN, hK, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, z0, H1, H1v, H1n, c1, c2, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X0 at *
  generalize (x) ^ ((N : ℤ)) = Z0 at *
  generalize I.ext.fn "Pq" [x ^ 2] = Q at *
  generalize eT0 : a + b * x ^ 2 + c * x ^ 4 = Y0 at *
  generalize eD0 : 2 * (N : 𝕜) + 4 * p + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩⟩

theorem rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩⟩

end OSR.Rubi
