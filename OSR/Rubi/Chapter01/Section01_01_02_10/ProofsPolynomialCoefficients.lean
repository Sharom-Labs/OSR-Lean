module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_10.StatedRule004
public import OSR.Toolkit.LinearCombination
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

/-! # Rubi section 1.1.2.10: more reductions with a polynomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction.body rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction.result rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1⟩ := hc
  obtain ⟨hf0, H1⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  have hK := coeff_zero hC (isPolynomialFunction_comp_sq hf)
  dsimp only [Heads.polynomialCoefficient] at hK
  obtain ⟨K, hKe⟩ : ∃ K, I.ext.fn "Pq" [(0 : 𝕜) ^ 2] = K := ⟨_, rfl⟩
  rw [hKe] at hK
  obtain ⟨p0, hp0⟩ := hf
  obtain ⟨q, hq, hv⟩ := exists_polynomialQuotient_by_sq hQ (p := p0 - Polynomial.C K)
      (f := ⟨fun v => I.ext.fn "Pq" [v ^ 2] + -1 * K, fun _ => True⟩)
      (fun v => ⟨trivial, by rw [Polynomial.eval_sub, Polynomial.eval_C, ← (hp0 _).2]; ring⟩)
      (by change _ + -1 * K = 0; rw [hKe]; ring) (g := ⟨fun v => v ^ 2, fun _ => True⟩) fun v => ⟨trivial, rfl⟩
  dsimp only [Heads.polynomialQuotient, Heads.polynomialCoefficient] at hK hq hv hdf
  have hv1 : I.ext.fn "Pq" [x ^ 2] = q x * x ^ 2 + K := by linear_combination hv x
  have p1 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * ((a + b * x ^ 2))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hK, hq, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv1, hdf, hK, hq, L.pow.pow_two, p1, p2, p3, H1, H1v, H1n, c1, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * x ^ 2) p = X0 at *
  generalize q x = Q at *
  generalize eT0 : a + b * x ^ 2 = Y0 at *
  field_simp
  subst eT0
  ring

theorem rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_10Rule004PolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
