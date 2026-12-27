module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_11.StatedRules001To004
public import OSR.Rubi.Chapter01.Section01_01_02_11.StatedRule006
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

/-! # Rubi section 1.1.2.11: more reductions with a polynomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction.body rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction.result rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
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
  have p1 := L.shift (v := x) (e := m + -1) (r := P.pow (x) m * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * ((a + b * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := x) (e := m + 1) (r := P.pow (x) m * (x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow (x) m) (1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := x) (e := m + 2) (r := P.pow (x) m * ((x)) ^ 2) (1) ((2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := x) (e := m + 2 + -1) (r := P.pow (x) m * (x)) (1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hK, hq, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv1, hdf, hK, hq, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, H1, H2, H1v, H2v, H1n, H2n, c1, c2, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (x) m = X0 at *
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize q x = Q at *
  generalize eT0 : a + b * x ^ 2 = Y0 at *
  generalize eD0 : m + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_02_11Rule004XPowerTimesPolynomialInXSquaredTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.body rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.result rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  have hcd : ∀ t, ConditionHoldsWithPowers I P env (.defined t) = DefinedWithPowers I P env t := fun _ => rfl
  simp only [rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, hcd] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hm : "x" ∉ (Expr.args [.var "c", .var "m", .var "a", .var "b", .var "p"]).varList := by decide
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  have p1 := L.shift (v := c * x) (e := m + -1) (r := P.pow (c * x) m * ((c * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * ((a + b * x ^ 2))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := c * x) (e := -1 * m) (r := (P.pow (c * x) m)⁻¹) (-1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := c * x) (e := -1 * m + -1) (r := (P.pow (c * x) m)⁻¹ * ((c * x))⁻¹) (-1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hdf, L.pow.pow_two, p1, p2, p3, p4, p5, p6, H1, H2, H1v, H2v, H1n, H2n, hm, false_imp_iff, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (c * x) m = X0 at *
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize eT0 : a + b * x ^ 2 = Y0 at *
  generalize eD0 : p + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_02_11Rule006XPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
