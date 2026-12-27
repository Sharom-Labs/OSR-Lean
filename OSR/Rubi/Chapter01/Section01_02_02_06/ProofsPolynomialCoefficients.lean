module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_06.StatedRule006AndUnreleasedRule008
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.2.6: more reductions with a polynomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.body rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.result rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  have hcd : ∀ t, ConditionHoldsWithPowers I P env (.defined t) = DefinedWithPowers I P env t := fun _ => rfl
  simp only [rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, hcd] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hm : "x" ∉ (Expr.args [.var "m", .var "a", .var "b", .var "c", .var "p"]).varList := by decide
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  have p1 := L.shift (v := x) (e := m + -1) (r := P.pow (x) m * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := x) (e := -1 * m) (r := (P.pow (x) m)⁻¹) (-1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := x) (e := -1 * m + -1) (r := (P.pow (x) m)⁻¹ * ((x))⁻¹) (-1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := x) (e := 2 + -1 * m) (r := (P.pow (x) m)⁻¹ * ((x)) ^ 2) (-1) ((2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := x) (e := 2 + -1 * m + -1) (r := (P.pow (x) m)⁻¹ * (x)) (-1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hdf, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, H1, H2, H1v, H2v, H1n, H2n, hm, false_imp_iff, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (x) m = X0 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize eT0 : a + b * x ^ 2 + c * x ^ 4 = Y0 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eT0 eD0 eD1
  ring

theorem rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_06Rule006XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.conditions rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.body rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.result rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  have hcd : ∀ t, ConditionHoldsWithPowers I P env (.defined t) = DefinedWithPowers I P env t := fun _ => rfl
  simp only [rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const, hcd] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hm : "x" ∉ (Expr.args [.var "m", .var "a", .var "b", .var "c", .var "p"]).varList := by decide
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  have p1 := L.shift (v := x) (e := m + -1) (r := P.pow (x) m * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * ((a + b * x ^ 2 + c * x ^ 4))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2 + c * x ^ 4) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := x) (e := -1 * m) (r := (P.pow (x) m)⁻¹) (-1) ((0)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := x) (e := -1 * m + -1) (r := (P.pow (x) m)⁻¹ * ((x))⁻¹) (-1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.shift (v := x) (e := 2 + -1 * m) (r := (P.pow (x) m)⁻¹ * ((x)) ^ 2) (-1) ((2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.shift (v := x) (e := 2 + -1 * m + -1) (r := (P.pow (x) m)⁻¹ * (x)) (-1) ((1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hdf, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, H1, H2, H1v, H2v, H1n, H2n, hm, false_imp_iff, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (x) m = X0 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize eT0 : a + b * x ^ 2 + c * x ^ 4 = Y0 at *
  generalize eD0 : p + 1 = D0 at *
  generalize eD1 : b ^ 2 + -1 * 4 * a * c = D1 at *
  field_simp
  subst eT0 eD0 eD1
  ring

theorem rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_02_06UnreleasedRule008XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads]) _ rfl)⟩

end OSR.Rubi
