module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_08.StatedRules007To021
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialCoefficients
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.2.8: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.conditions rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.body rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.result rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨⟨hf0, H1⟩, ⟨R1, V1⟩⟩ := hF
  have R1n : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := polynomial_coefficients_of_degree_le_three LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hk3 hv
  have p1 := L.shift (v := d + e * x) (e := q + -1) (r := P.pow (d + e * x) q * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x) (e := q + -1 * 1) (r := P.pow (d + e * x) q * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * x) (e := q + -1 * 1 + -1) (r := P.pow (d + e * x) q * (((d + e * x)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, hk3, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, hk3, L.pow.pow_two, p1, p2, p3, H1, H1v, H1n, V1, R1, R1n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) q = X0 at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eD0 : q + 2 = D0 at *
  have S0 := L.root_sq _ R1
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = W0 at *
  generalize T0e : a + b * x ^ 2 + c * x ^ 4 = T0 at *
  subst S0
  obtain rfl : a = W0 ^ 2 - (b*x^2 + c*x^4) := by linear_combination T0e
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule013PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.conditions rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.body rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.result rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨⟨hf0, H1⟩, ⟨R1, V1⟩⟩ := hF
  have R1n : a + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := polynomial_coefficients_of_degree_le_three LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hk3 hv
  have p1 := L.shift (v := d + e * x) (e := q + -1) (r := P.pow (d + e * x) q * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x) (e := q + -1 * 1) (r := P.pow (d + e * x) q * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * x) (e := q + -1 * 1 + -1) (r := P.pow (d + e * x) q * (((d + e * x)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, hk3, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, hk3, L.pow.pow_two, p1, p2, p3, H1, H1v, H1n, V1, R1, R1n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) q = X0 at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eD0 : q + 2 = D0 at *
  have S0 := L.root_sq _ R1
  generalize I.root (a + c * x ^ 4) 2 = W0 at *
  generalize T0e : a + c * x ^ 4 = T0 at *
  subst S0
  obtain rfl : a = W0 ^ 2 - (c*x^4) := by linear_combination T0e
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule014PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.conditions rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.body rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.result rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨⟨hf0, H1⟩, ⟨R1, V1⟩⟩ := hF
  have R1n : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := polynomial_coefficients_of_degree_le_three LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hk3 hv
  have p1 := L.shift (v := d + e * x) (e := q + -1) (r := P.pow (d + e * x) q * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x) (e := q + 1) (r := P.pow (d + e * x) q * (d + e * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * x) (e := q + 1 + -1) (r := P.pow (d + e * x) q) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, hk3, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, hk3, L.pow.pow_two, p1, p2, p3, H1, H1v, H1n, V1, R1, R1n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) q = X0 at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eD0 : q + 1 = D0 at *
  generalize eD1 : c * d ^ 4 + b * d ^ 2 * e ^ 2 + a * e ^ 4 = D1 at *
  have S0 := L.root_sq _ R1
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = W0 at *
  generalize T0e : a + b * x ^ 2 + c * x ^ 4 = T0 at *
  subst S0
  obtain rfl : a = W0 ^ 2 - (b*x^2 + c*x^4) := by linear_combination T0e
  field_simp
  subst eT0 eD0 eD1
  ring

theorem rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule015PolynomialTimesLinearPowerOverSqrtQuarticTrinomialReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.conditions rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.body rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.result rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨⟨hf0, H1⟩, ⟨R1, V1⟩⟩ := hF
  have R1n : a + c * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := polynomial_coefficients_of_degree_le_three LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hk3 hv
  have p1 := L.shift (v := d + e * x) (e := q + -1) (r := P.pow (d + e * x) q * ((d + e * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := d + e * x) (e := q + 1) (r := P.pow (d + e * x) q * (d + e * x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := d + e * x) (e := q + 1 + -1) (r := P.pow (d + e * x) q) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, hk3, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, hk3, L.pow.pow_two, p1, p2, p3, H1, H1v, H1n, V1, R1, R1n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) q = X0 at *
  generalize eT0 : d + e * x = Y0 at *
  generalize eD0 : q + 1 = D0 at *
  generalize eD1 : c * d ^ 4 + a * e ^ 4 = D1 at *
  have S0 := L.root_sq _ R1
  generalize I.root (a + c * x ^ 4) 2 = W0 at *
  generalize T0e : a + c * x ^ 4 = T0 at *
  subst S0
  obtain rfl : a = W0 ^ 2 - (c*x^4) := by linear_combination T0e
  field_simp
  subst eT0 eD0 eD1
  ring

theorem rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_02_02_08Rule016PolynomialTimesLinearPowerOverSqrtQuarticBinomialReduction.heads]) _ rfl)⟩

end OSR.Rubi
