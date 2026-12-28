module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedConjugateFactors
import Mathlib.Data.String.Basic
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.2.1.2: a constant taken out of two powers, corrected

The normalized conjugate factor may be constant.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit


/-- Allow a constant conjugate factor, without changing the power branches. -/
def rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales : CalculusRule := { rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected with
  id := "integration.rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:50"
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "m")) (.gt (.var "d") (.int 0)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .or (.int (.var "p")) (.nint (.var "m"))] }

def rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales.heads : List HeadSemantics := []

/-- Allow a constant conjugate factor, without changing the power branches. -/
def rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales : CalculusRule := { rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected with
  id := "integration.rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:42"
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "m")) (.gt (.var "d") (.int 0)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .or (.int (.var "p")) (.nint (.var "m"))] }

def rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales.heads : List HeadSemantics := []

private theorem conjugate_with_constant_factor_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} {cs : List Condition} (hcs : ∀ env, AllConditionsHold I P env cs → AllConditionsHold I P env rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales.conditions)
    (hB : RestrictedIntegrandHasValueAndPowers I P cs rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))), (.var "m")),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "e") (.int (-1))))),
          (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" cs F' rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.result rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  replace hc := hcs env hc
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp (config := {decide := true}) only [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales, rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected, rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
    Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
    List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
    Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
    Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
    not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
    Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
    implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, rfl⟩, q1, q2, d0, e0, _⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨y1, y2, z1⟩ := hz
  obtain ⟨g1, g2⟩ := L.take_constant (p := m) q2
    (show d + e * x = d * (1 + e * x * d⁻¹) by field_simp) h1 y1
  have eQ : a + b * x + c * x ^ 2 = d * (1 + e * x * d⁻¹) * (a * d⁻¹ + c * x * e⁻¹) := by
    field_simp
    linear_combination -x * q1
  have Q0 := L.pow.ne_zero _ _ h2
  have Y0 := L.pow.ne_zero _ _ y2
  have Z0 := L.pow.ne_zero _ _ z1
  have cc : ∀ {u : 𝕜}, P.powDefined u p → P.powDefined u (p + -1 * (j : 𝕜)) ∧
      P.pow u p = P.pow u (p + -1 * (j : 𝕜)) * u ^ j := fun {u} h => by
    have u0 := L.pow.ne_zero _ _ h
    obtain ⟨g, w⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := u) (p := p) (q := p) 1 0 (-j)
      (p + -1 * (j : 𝕜)) h h (by push_cast; ring)
    refine ⟨g, ?_⟩
    rw [w, zpow_one, zpow_zero, mul_one, zpow_neg, inv_mul_cancel_right₀ (zpow_ne_zero j u0)]
  obtain ⟨k1, w1⟩ := cc h2
  obtain ⟨k2, w2⟩ := cc y2
  obtain ⟨k3, w3⟩ := cc z1
  obtain ⟨k4, w4⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := d) (p := m) (q := m) 1 0 j (m + (j : 𝕜)) g1 g1
    (by push_cast; ring)
  obtain ⟨k5, w5⟩ := L.alg.add (1 + e * x * d⁻¹) m p y1 y2
  have oh : a * d⁻¹ + c * e⁻¹ * x = a * d⁻¹ + c * x * e⁻¹ := by ring
  rw [oh]
  have n1 := L.alg.ne_zero _ _ k1
  have n2 := L.alg.ne_zero _ _ k2
  have n3 := L.alg.ne_zero _ _ k3
  refine ⟨by simp_all, by simp_all, ?_, ?_⟩
  · have l := logarithmic_derivative_mul_sub_eq_zero (p + -1 * (j : 𝕜)) Y0 Z0 (z := (a + b * x + c * x ^ 2) * d⁻¹)
      (u' := e * d⁻¹) (v' := c * e⁻¹) (z' := (b + c * (2 * x)) * d⁻¹) (by rw [eQ]; field_simp) (by
        field_simp
        linear_combination -q1)
    have t : (b + c * (2 * x)) * d⁻¹ * ((a + b * x + c * x ^ 2) * d⁻¹)⁻¹ =
        (b + c * (2 * x)) * (a + b * x + c * x ^ 2)⁻¹ := by field_simp
    rw [t] at l
    linear_combination -l
  · rw [g2, w1, w5, w2, w3, w4, zpow_one, zpow_zero, mul_one, eQ, mul_zpow, mul_zpow, ← eQ]
    generalize P.pow (a + b * x + c * x ^ 2) (p + -1 * (j : 𝕜)) = X1 at *
    generalize P.pow (1 + e * x * d⁻¹) (p + -1 * (j : 𝕜)) = X2 at *
    generalize P.pow (a * d⁻¹ + c * x * e⁻¹) (p + -1 * (j : 𝕜)) = X3 at *
    field_simp

theorem rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales.heads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales
      .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales.heads], fun E _ =>
    conjugate_with_constant_factor_holds_of_laws (InterpretationLaws.realWithHeads E) (fun _ h => h) (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp (config := {decide := true}) only [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales, rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
    Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
    List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
    Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
    Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
    not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
    Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
    implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero] at hc
  simp (config := {decide := true}) only [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
    Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
    List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
    Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
    Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
    not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
    Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
    implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero] at hx
  simp (config := {decide := true}) only [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
    Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
    List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
    Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
    Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
    not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
    Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
    implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero]
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  obtain ⟨-, q1, q2, d0, e0, q3⟩ := hc
  obtain ⟨h1, h2⟩ := hx
  have eY : d + e * x = d * (1 + e * x * d⁻¹) := by field_simp
  have eQ : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * x * e⁻¹) := by
    field_simp
    linear_combination -x * q1
  have y1 := powDefined_of_mul_of_int_or_pos_real (E := E) (p := m) h1 q2 eY
  have Q0 : a + b * x + c * x ^ 2 ≠ 0 := (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ h2
  have U0 := left_ne_zero_of_mul (eQ ▸ Q0)
  have Z0 := right_ne_zero_of_mul (eQ ▸ Q0)
  have Y0 := right_ne_zero_of_mul (eY ▸ U0)
  by_cases hp : ∃ i : ℤ, p = i
  · exact ⟨y1, .inr ⟨Y0, hp⟩, .inr ⟨Z0, hp⟩⟩
  have hm := q3.resolve_left hp
  have d1 := q2.resolve_left hm
  have u1 : 0 < d + e * x := h1.resolve_right fun h => hm h.2
  have y2 : 0 < 1 + e * x * d⁻¹ := y1.resolve_right fun h => hm h.2
  have Q1 : 0 < a + b * x + c * x ^ 2 := h2.resolve_right fun h => hp h.2
  exact ⟨y1, .inl y2, .inl (pos_of_mul_pos_right (eQ ▸ Q1) u1.le)⟩

theorem rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales.heads rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales .real :=
  rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrectedWithWrittenScales_holds_real

end OSR.Rubi
