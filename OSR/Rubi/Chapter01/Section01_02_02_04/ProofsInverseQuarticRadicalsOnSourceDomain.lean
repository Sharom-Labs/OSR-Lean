module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-! # Real source domains for reciprocal quartic radicals -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit


/-- Use the existing monomial power and retain only the domain of the normalized radicals. -/
def rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain : CalculusRule := { rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting with
  id := "integration.rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:71"
  conditions := [] }

def rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain.conditions rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain.body F'
      [((.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add
        (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))) (.app2 .mul (.var "a") (.pow (.pow (.var "x") (.int 4)) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain.conditions F' rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain.result rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp (config := {decide := true}) only [rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain, rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
    Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
    List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
    Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
    Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
    not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
    Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
    implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨hz1, hz2⟩ := hz
  have x0 := L.pow.ne_zero _ _ hF.1
  have x3 := (L.powDefined_sub_ofNat_iff (p := m) 3).2 hF.1
  have x4 : P.pow x (m + -1 * 3) = P.pow x m / x ^ 3 := by
    have := L.pow_sub_ofNat (p := m) x0 3
    rw [show m + -1 * 3 = m + -3 by ring, div_eq_mul_inv]
    exact this
  obtain ⟨-, hF⟩ := hF
  have key : ∀ {v : 𝕜}, P.powDefined v 2⁻¹ → I.rootDefined v 2 ∧ I.root v 2 ≠ 0 := fun {v} h => by
    have := L.root_of_half _ _ 1 h (by push_cast; norm_num)
    exact ⟨this, L.root_ne_zero this (L.pow.ne_zero _ _ h)⟩
  obtain ⟨r1, r2⟩ := key hz1
  obtain ⟨r3, r4⟩ := key hz2
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have u0 := L.ne_zero_of_root_ne_zero h1 (left_ne_zero_of_mul h3)
  have v0 := L.ne_zero_of_root_ne_zero h2 (right_ne_zero_of_mul h3)
  obtain ⟨n1, l1⟩ := logDeriv_add_div_sq x0 u0
  obtain ⟨n2, l2⟩ := logDeriv_inverse_even_quartic x0 v0
  have y2 := pow_ne_zero 2 x0
  have y4 := pow_ne_zero 4 x0
  have y3 := pow_ne_zero 3 x0
  refine ⟨by clear l1 l2 hc hB; simp_all, by clear l1 l2 hc hB; simp_all, ?_, ?_⟩
  · linear_combination 2⁻¹ * l1 + 2⁻¹ * l2
  · rw [x4]
    generalize I.root (e + d * (x ^ 2)⁻¹) 2 = X1 at *
    generalize I.root (c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹) 2 = X2 at *
    field_simp

theorem rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain.heads rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain.heads], fun E _ => rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp (config := {decide := true}) only [rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewritingOnRealSourceDomain, rubi01_02_02_04Rule101XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialRewriting, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
    Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
    List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
    Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
    Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
    not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
    Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
    implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  have x0 := L.pow.ne_zero _ _ hx.1
  replace hx := hx.2
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  have u0 := L.ne_zero_of_root_ne_zero h1 (left_ne_zero_of_mul h3)
  have v0 := L.ne_zero_of_root_ne_zero h2 (right_ne_zero_of_mul h3)
  have u1 : 0 < d + e * x ^ 2 := lt_of_le_of_ne h1.2 (Ne.symm u0)
  have v1 : 0 < a + b * x ^ 2 + c * x ^ 4 := lt_of_le_of_ne h2.2 (Ne.symm v0)
  have u2 : 0 < e + d * (x ^ 2)⁻¹ := by
    rw [show e + d * (x ^ 2)⁻¹ = (d + e * x ^ 2) * (x ^ 2)⁻¹ by field_simp; ring]
    positivity
  have v2 : 0 < c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹ := by
    rw [show c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹ = (a + b * x ^ 2 + c * x ^ 4) * (x ^ 4)⁻¹ by
      field_simp; ring]
    exact mul_pos v1 (by positivity)
  exact ⟨.inl u2, .inl v2⟩

/-- Use the existing monomial power and retain only the domain of the normalized radicals. -/
def rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain : CalculusRule := { rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting with
  id := "integration.rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:72"
  conditions := [] }

def rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain.conditions rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain.body F'
      [((.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "c")
        (.app2 .mul (.var "a") (.pow (.pow (.var "x") (.int 4)) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain.conditions F' rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain.result rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp (config := {decide := true}) only [rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain, rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
    Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
    List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
    Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
    Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
    not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
    Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
    implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨hz1, hz2⟩ := hz
  have x0 := L.pow.ne_zero _ _ hF.1
  have x3 := (L.powDefined_sub_ofNat_iff (p := m) 3).2 hF.1
  have x4 : P.pow x (m + -1 * 3) = P.pow x m / x ^ 3 := by
    have := L.pow_sub_ofNat (p := m) x0 3
    rw [show m + -1 * 3 = m + -3 by ring, div_eq_mul_inv]
    exact this
  obtain ⟨-, hF⟩ := hF
  have key : ∀ {v : 𝕜}, P.powDefined v 2⁻¹ → I.rootDefined v 2 ∧ I.root v 2 ≠ 0 := fun {v} h => by
    have := L.root_of_half _ _ 1 h (by push_cast; norm_num)
    exact ⟨this, L.root_ne_zero this (L.pow.ne_zero _ _ h)⟩
  obtain ⟨r1, r2⟩ := key hz1
  obtain ⟨r3, r4⟩ := key hz2
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have u0 := L.ne_zero_of_root_ne_zero h1 (left_ne_zero_of_mul h3)
  have v0 := L.ne_zero_of_root_ne_zero h2 (right_ne_zero_of_mul h3)
  obtain ⟨n1, l1⟩ := logDeriv_add_div_sq x0 u0
  obtain ⟨n2, l2⟩ := logDeriv_inverse_even_quartic (a := a) (b := 0) (c := c) x0 (by simpa using v0)
  simp only [zero_mul, add_zero, zero_add] at n2 l2
  have y2 := pow_ne_zero 2 x0
  have y4 := pow_ne_zero 4 x0
  have y3 := pow_ne_zero 3 x0
  refine ⟨by clear l1 l2 hc hB; simp_all, by clear l1 l2 hc hB; simp_all, ?_, ?_⟩
  · linear_combination 2⁻¹ * l1 + 2⁻¹ * l2
  · rw [x4]
    generalize I.root (e + d * (x ^ 2)⁻¹) 2 = X1 at *
    generalize I.root (c + a * (x ^ 4)⁻¹) 2 = X2 at *
    field_simp

theorem rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain.heads rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain.heads], fun E _ => rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp (config := {decide := true}) only [rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingOnRealSourceDomain, rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
    Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
    List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
    Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
    Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
    not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
    Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
    implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero] at hc hx ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  have x0 := L.pow.ne_zero _ _ hx.1
  replace hx := hx.2
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  have u0 := L.ne_zero_of_root_ne_zero h1 (left_ne_zero_of_mul h3)
  have v0 := L.ne_zero_of_root_ne_zero h2 (right_ne_zero_of_mul h3)
  have u1 : 0 < d + e * x ^ 2 := lt_of_le_of_ne h1.2 (Ne.symm u0)
  have v1 : 0 < a + c * x ^ 4 := lt_of_le_of_ne h2.2 (Ne.symm v0)
  have u2 : 0 < e + d * (x ^ 2)⁻¹ := by
    rw [show e + d * (x ^ 2)⁻¹ = (d + e * x ^ 2) * (x ^ 2)⁻¹ by field_simp; ring]
    positivity
  have v2 : 0 < c + a * (x ^ 4)⁻¹ := by
    rw [show c + a * (x ^ 4)⁻¹ = (a + c * x ^ 4) * (x ^ 4)⁻¹ by field_simp; ring]
    exact mul_pos v1 (by positivity)
  exact ⟨.inl u2, .inl v2⟩

/-- Use the existing monomial power and retain only the domain of the normalized radicals. -/
def rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals : CalculusRule := { rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting with
  id := "integration.rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:72"
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0)] }

def rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals.conditions rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals.body F'
      [((.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "c")
        (.app2 .mul (.var "a") (.pow (.pow (.var "x") (.int 4)) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals.conditions F' rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals.result rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp (config := {decide := true}) only [rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals, rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
    Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
    List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
    Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
    Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
    not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
    Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
    implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨hz1, hz2⟩ := hz
  have x0 := L.pow.ne_zero _ _ hF.1
  have x3 := (L.powDefined_sub_ofNat_iff (p := m) 3).2 hF.1
  have x4 : P.pow x (m + -1 * 3) = P.pow x m / x ^ 3 := by
    have := L.pow_sub_ofNat (p := m) x0 3
    rw [show m + -1 * 3 = m + -3 by ring, div_eq_mul_inv]
    exact this
  obtain ⟨-, hF⟩ := hF
  have key : ∀ {v : 𝕜}, P.powDefined v 2⁻¹ → I.rootDefined v 2 ∧ I.root v 2 ≠ 0 := fun {v} h => by
    have := L.root_of_half _ _ 1 h (by push_cast; norm_num)
    exact ⟨this, L.root_ne_zero this (L.pow.ne_zero _ _ h)⟩
  obtain ⟨r1, r2⟩ := key hz1
  obtain ⟨r3, r4⟩ := key hz2
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have u0 := L.ne_zero_of_root_ne_zero h1 (left_ne_zero_of_mul h3)
  have v0 := L.ne_zero_of_root_ne_zero h2 (right_ne_zero_of_mul h3)
  obtain ⟨n1, l1⟩ := logDeriv_add_div_sq x0 u0
  obtain ⟨n2, l2⟩ := logDeriv_inverse_even_quartic (a := a) (b := 0) (c := c) x0 (by simpa using v0)
  simp only [zero_mul, add_zero, zero_add] at n2 l2
  have y2 := pow_ne_zero 2 x0
  have y4 := pow_ne_zero 4 x0
  have y3 := pow_ne_zero 3 x0
  refine ⟨by clear l1 l2 hc hB; simp_all, by clear l1 l2 hc hB; simp_all, ?_, ?_⟩
  · linear_combination 2⁻¹ * l1 + 2⁻¹ * l2
  · rw [x4]
    generalize I.root (e + d * (x ^ 2)⁻¹) 2 = X1 at *
    generalize I.root (c + a * (x ^ 4)⁻¹) 2 = X2 at *
    field_simp

theorem rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals.conditions rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals.body rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  simp (config := {decide := true}) only [rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals, rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
    Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
    List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
    Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
    Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
    not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
    Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
    implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero] at hc'
  simp only [rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals, rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      simp (config := {decide := true}) only [rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals, rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
        Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
        List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
        Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
        Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
        Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
        not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
        Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
        Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
        implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero]
      simp_all)
  · exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      simp (config := {decide := true}) only [rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals, rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
        Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
        List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
        Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
        Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
        Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
        not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
        Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
        Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
        implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero]
      simp_all)

theorem rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals.heads rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals.heads]) rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewritingWithVaryingNormalizedRadicals, rubi01_02_02_04Rule102XPowerOverProductOfSqrtQuadraticBinomialAndSqrtQuarticBinomialRewriting]))

end OSR.Rubi
