module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules006To080
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules022To061
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialConstantTerm
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.4.1: reductions with a polynomial factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction.conditions rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction.body rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction.result rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨hf0, ⟨H1, H2⟩⟩ := hF
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨j, hj⟩ := natural_succ LP c1 c2
  obtain ⟨K, hK⟩ := exists_coeff hC hf (k := n + -1 * 1) (j) (by linear_combination hj)
  dsimp only [Heads.polynomialCoefficient] at hK
  have p1 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p * ((a + b * P.pow x n))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b * P.pow x n)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b * P.pow x n) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := x) (e := n + -1 * 1 + -1) (r := P.pow (x) n * (((x)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hK, mul_ne_zero_iff, mul_eq_zero]
  simp only [hdf, hK, L.pow.pow_two, p1, p2, p3, p4, p5, p6, H2, H1, H1v, H2v, H2n, H1n, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * P.pow x n) p = X0 at *
  generalize P.pow (x) n = X1 at *
  generalize eT0 : a + b * P.pow x n = Y0 at *
  generalize eD0 : p + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction.heads rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction.heads rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_04_01Rule021PolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction.conditions rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction.body rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction.result rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨j, hj⟩ := natural_succ LP c1 c2
  obtain rfl : n = m + (j : 𝕜) + 1 := by linear_combination hj
  obtain ⟨⟨hf0, H1⟩, ⟨H2, H3⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨K, hK⟩ := exists_coeff hC hf (k := m + (j : 𝕜) + 1 + -1 * m + -1 * 1) (j) (by ring)
  dsimp only [Heads.polynomialCoefficient] at hK
  have p1 := L.shift (v := x) (e := m + (j : 𝕜) + 1) (r := P.pow (x) m * ((x) ^ ((j : ℤ)) * (x))) (1) ((j : ℤ) + (1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢ H1 H1n H1v H3 H3n H3v
  have p2 := L.shift (v := x) (e := m + -1) (r := P.pow (x) m * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * (P.pow (x) m * ((x) ^ ((j : ℤ)) * (x)))) (e := p + -1) (r := P.pow (a + b * (P.pow (x) m * ((x) ^ ((j : ℤ)) * (x)))) p * ((a + b * (P.pow (x) m * ((x) ^ ((j : ℤ)) * (x)))))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := x) (e := m + (j : 𝕜) + 1 + -1) (r := P.pow (x) m * (x) ^ ((j : ℤ))) (1) ((j : ℤ)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * (P.pow (x) m * ((x) ^ ((j : ℤ)) * (x)))) (e := p + 1) (r := P.pow (a + b * (P.pow (x) m * ((x) ^ ((j : ℤ)) * (x)))) p * (a + b * (P.pow (x) m * ((x) ^ ((j : ℤ)) * (x))))) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * (P.pow (x) m * ((x) ^ ((j : ℤ)) * (x)))) (e := p + 1 + -1) (r := P.pow (a + b * (P.pow (x) m * ((x) ^ ((j : ℤ)) * (x)))) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.pow_eq_of_zpow_eq (v := x) (e := m + (j : 𝕜) + 1 + -1 * m + -1 * 1) (r := (x) ^ ((j : ℤ))) ((j : ℤ)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.pow_eq_of_zpow_eq (v := x) (e := m + (j : 𝕜) + 1 + -1 * m + -1 * 1 + -1) (r := ((x) ^ ((j : ℤ)) * ((x))⁻¹)) ((j : ℤ) + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hK, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero ((j : ℤ)) H1n
  simp only [hdf, hK, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, z0, H1, H3, H2, H1v, H3v, H1n, H3n, H2n, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * (P.pow (x) m * ((x) ^ ((j : ℤ)) * (x)))) p = X0 at *
  generalize P.pow (x) m = X1 at *
  generalize (x) ^ ((j : ℤ)) = Z0 at *
  generalize eT0 : a + b * (P.pow (x) m * ((x) ^ ((j : ℤ)) * (x))) = Y0 at *
  generalize eD0 : m + (j : 𝕜) + 1 = D0 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eT0 eD0 eD1
  ring

theorem rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction.heads rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction.heads rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_04_01Rule022PolynomialTimesXPowerTimesBinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
