module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules002To048
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialDerivative
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.1.3.7: reductions with the derivative of a polynomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hD : I.ext.GivesMeaning Heads.derivative.sym Heads.derivativeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction.conditions rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction.body rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction.result rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨⟨s1, h1⟩, c1, c2, c3⟩ := hc
  obtain ⟨hf0, ⟨H1, H2⟩⟩ := hF
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD (IsPolynomialFunction.everywhere hf) x
  have hD3 := derivative_value hD (f := ⟨fun v => v * I.ext.fn "Pq" [v], fun _ => True⟩) (fun _ => trivial)
    ((hasDerivAt_id' x).mul hD2)
  dsimp only [Heads.derivative] at hD1 hD2 hD3
  have p1 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p * ((a + b * P.pow x n))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b * P.pow x n)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b * P.pow x n) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hD1, hD3, mul_ne_zero_iff, mul_eq_zero]
  simp only [hD2, Filter.eventually_true, hdf, hD1, hD3, L.pow.pow_two, p1, p2, p3, p4, H2, H1, H1v, H2v, H2n, H1n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize I.ext.fn "Pq" [x] = Q at *
  generalize P.pow (a + b * P.pow x n) p = X0 at *
  generalize P.pow (x) n = X1 at *
  generalize eT0 : a + b * P.pow x n = Y0 at *
  generalize eD0 : p + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction.heads rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.derivative],
    fun E hE => rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.derivative (by simp [rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction.heads rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.derivative],
    fun E hE => rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.derivative (by simp [rubi01_01_03_07Rule007PolynomialTimesBinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
