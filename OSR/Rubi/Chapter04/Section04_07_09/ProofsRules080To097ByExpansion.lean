module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 4.7.9 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The sine is odd. -/
theorem Section04_07_09.sin_neg_of_interpretationLaws [CharZero 𝕜] (F : TrigAndExpLaws I) (w : 𝕜) : I.sin (-w) = -I.sin w := by
  have a := F.sin_add 0 0
  have b := F.cos_add 0 0
  have c := F.sq 0
  rw [add_zero] at a b
  have s0 : I.sin 0 = 0 := by
    by_contra h
    have h1 : 2 * I.cos 0 = 1 := mul_left_cancel₀ h (by linear_combination -a)
    exact one_ne_zero (α := 𝕜) (by linear_combination I.cos 0 * h1 + b - c)
  have c0 : I.cos 0 = 1 := by
    linear_combination b + c - 2 * I.sin 0 * s0
  have a' := F.sin_add w (-w)
  have b' := F.cos_add w (-w)
  rw [add_neg_cancel] at a' b'
  linear_combination (-I.sin (-w)) * F.sq w + I.cos w * (s0 - a') + I.sin w * (b' - c0)

/-- `rubi04_07_09Rule096TwoSecsExpansion` with a change: the condition sin((b c - a d)/d) ≠ 0 in place of b c ≠ a d. Without it:
the result contains csc((b c - a d)/d), which has no value where that angle is a multiple of π; b c
≠ a d is not enough. -/
def rubi04_07_09Rule096TwoSecsExpansionNondegenerate : CalculusRule := {rubi04_07_09Rule096TwoSecsExpansion with
  id := rubi04_07_09Rule096TwoSecsExpansion.id ++ "Nondegenerate"
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0), 
    .ne (.var "b") (.int 0), 
    .ne (.app1 .sin (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1))))) (.int 0)]}

theorem rubi04_07_09Rule096TwoSecsExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule096TwoSecsExpansionNondegenerate.conditions rubi04_07_09Rule096TwoSecsExpansionNondegenerate.body rubi04_07_09Rule096TwoSecsExpansionNondegenerate.result
      rubi04_07_09Rule096TwoSecsExpansionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule096TwoSecsExpansionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule096TwoSecsExpansionNondegenerate, rubi04_07_09Rule096TwoSecsExpansion,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hc
  replace H3 := H3.2
  obtain ⟨H4, H5⟩ := hF
  have h4 := L.fn.sec_ne _ H4
  have h5 := L.fn.sec_ne _ H5
  have s1 := L.fn.sq (a + b * x)
  have s2 := L.fn.sq (c + d * x)
  have hd : (b - d) * (b + d) = 0 := by linear_combination H1
  rcases mul_eq_zero.1 hd with hd | hd
  · obtain rfl : d = b := by linear_combination -hd
    have e : c + d * x = (d * c + -1 * a * d) * d⁻¹ + (a + d * x) := by field_simp; ring
    have k1 := L.fn.sin_add ((d * c + -1 * a * d) * d⁻¹) (a + d * x)
    have k2 := L.fn.cos_add ((d * c + -1 * a * d) * d⁻¹) (a + d * x)
    rw [← e] at k1 k2
    have k : I.sin ((d * c + -1 * a * d) * d⁻¹) = I.sin (c + d * x) * I.cos (a + d * x) -
        I.cos (c + d * x) * I.sin (a + d * x) := by
      rw [k1, k2]
      linear_combination -I.sin ((d * c + -1 * a * d) * d⁻¹) * s1
    have hc := L.fn.csc_of _ H3
    refine ⟨⟨L.fn.tan_of _ h4, L.fn.tan_of _ h5⟩, by tauto, ?_⟩
    simp only [L.fn.sec_eq, L.fn.tan_eq, L.fn.csc_eq]
    rw [k] at H3 ⊢
    field_simp
    ring
  · obtain rfl : d = -b := by linear_combination hd
    have e : (b * c + -1 * a * -b) * b⁻¹ = (a + b * x) + (c + -b * x) := by field_simp; ring
    have e' : (b * c + -1 * a * -b) * (-b)⁻¹ = -((b * c + -1 * a * -b) * b⁻¹) := by
      rw [inv_neg]; ring
    have k := L.fn.sin_add (a + b * x) (c + -b * x)
    rw [← e] at k
    rw [e', Section04_07_09.sin_neg_of_interpretationLaws L.fn] at H3
    have h0 := neg_ne_zero.1 H3
    have hb : ¬-b = 0 := neg_ne_zero.2 H2
    have hc := L.fn.csc_of _ h0
    have hc' : I.fnDefined .csc (-((b * c + -1 * a * -b) * b⁻¹)) :=
      L.fn.csc_of _ (by rw [Section04_07_09.sin_neg_of_interpretationLaws L.fn]; exact H3)
    rw [e']
    refine ⟨⟨L.fn.tan_of _ h4, L.fn.tan_of _ h5⟩, by tauto, ?_⟩
    simp only [L.fn.sec_eq, L.fn.tan_eq, L.fn.csc_eq, Section04_07_09.sin_neg_of_interpretationLaws L.fn]
    rw [k] at h0 ⊢
    generalize I.sin (a + b * x) = S1 at *
    generalize I.cos (a + b * x) = C1 at *
    generalize I.sin (c + -b * x) = S2 at *
    generalize I.cos (c + -b * x) = C2 at *
    field_simp

theorem rubi04_07_09Rule096TwoSecsExpansionNondegenerate_holds_real : rubi04_07_09Rule096TwoSecsExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_09Rule096TwoSecsExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule096TwoSecsExpansionNondegenerate_holds_complex : rubi04_07_09Rule096TwoSecsExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule096TwoSecsExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_07_09Rule097TwoCscsExpansion` with a change: the condition sin((b c - a d)/d) ≠ 0 in place of b c ≠ a d. Without it:
the result contains csc((b c - a d)/d), which has no value where that angle is a multiple of π; b c
≠ a d is not enough. -/
def rubi04_07_09Rule097TwoCscsExpansionNondegenerate : CalculusRule := {rubi04_07_09Rule097TwoCscsExpansion with
  id := rubi04_07_09Rule097TwoCscsExpansion.id ++ "Nondegenerate"
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0), 
    .ne (.var "b") (.int 0), 
    .ne (.app1 .sin (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "d") (.int (-1))))) (.int 0)]}

theorem rubi04_07_09Rule097TwoCscsExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule097TwoCscsExpansionNondegenerate.conditions rubi04_07_09Rule097TwoCscsExpansionNondegenerate.body rubi04_07_09Rule097TwoCscsExpansionNondegenerate.result
      rubi04_07_09Rule097TwoCscsExpansionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule097TwoCscsExpansionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule097TwoCscsExpansionNondegenerate, rubi04_07_09Rule097TwoCscsExpansion,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hc
  replace H3 := H3.2
  obtain ⟨H4, H5⟩ := hF
  have h4 := L.fn.csc_ne _ H4
  have h5 := L.fn.csc_ne _ H5
  have s1 := L.fn.sq (a + b * x)
  have s2 := L.fn.sq (c + d * x)
  have hd : (b - d) * (b + d) = 0 := by linear_combination H1
  rcases mul_eq_zero.1 hd with hd | hd
  · obtain rfl : d = b := by linear_combination -hd
    have e : c + d * x = (d * c + -1 * a * d) * d⁻¹ + (a + d * x) := by field_simp; ring
    have k1 := L.fn.sin_add ((d * c + -1 * a * d) * d⁻¹) (a + d * x)
    have k2 := L.fn.cos_add ((d * c + -1 * a * d) * d⁻¹) (a + d * x)
    rw [← e] at k1 k2
    have k : I.sin ((d * c + -1 * a * d) * d⁻¹) = I.sin (c + d * x) * I.cos (a + d * x) -
        I.cos (c + d * x) * I.sin (a + d * x) := by
      rw [k1, k2]
      linear_combination -I.sin ((d * c + -1 * a * d) * d⁻¹) * s1
    have hc := L.fn.csc_of _ H3
    refine ⟨⟨L.fn.cot_of _ h4, L.fn.cot_of _ h5⟩, by tauto, ?_⟩
    simp only [L.fn.cot_eq, L.fn.csc_eq]
    rw [k] at H3 ⊢
    field_simp
    ring
  · obtain rfl : d = -b := by linear_combination hd
    have e : (b * c + -1 * a * -b) * b⁻¹ = (a + b * x) + (c + -b * x) := by field_simp; ring
    have e' : (b * c + -1 * a * -b) * (-b)⁻¹ = -((b * c + -1 * a * -b) * b⁻¹) := by
      rw [inv_neg]; ring
    have k := L.fn.sin_add (a + b * x) (c + -b * x)
    rw [← e] at k
    rw [e', Section04_07_09.sin_neg_of_interpretationLaws L.fn] at H3
    have h0 := neg_ne_zero.1 H3
    have hb : ¬-b = 0 := neg_ne_zero.2 H2
    have hc := L.fn.csc_of _ h0
    have hc' : I.fnDefined .csc (-((b * c + -1 * a * -b) * b⁻¹)) :=
      L.fn.csc_of _ (by rw [Section04_07_09.sin_neg_of_interpretationLaws L.fn]; exact H3)
    rw [e']
    refine ⟨⟨L.fn.cot_of _ h4, L.fn.cot_of _ h5⟩, by tauto, ?_⟩
    simp only [L.fn.cot_eq, L.fn.csc_eq, Section04_07_09.sin_neg_of_interpretationLaws L.fn]
    rw [k] at h0 ⊢
    generalize I.sin (a + b * x) = S1 at *
    generalize I.cos (a + b * x) = C1 at *
    generalize I.sin (c + -b * x) = S2 at *
    generalize I.cos (c + -b * x) = C2 at *
    field_simp
    ring

theorem rubi04_07_09Rule097TwoCscsExpansionNondegenerate_holds_real : rubi04_07_09Rule097TwoCscsExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_09Rule097TwoCscsExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule097TwoCscsExpansionNondegenerate_holds_complex : rubi04_07_09Rule097TwoCscsExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule097TwoCscsExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction` with a change: the zeros of sin(a x) are left out (`excluded`: sin(a x)). Without it:
the integrand has a finite value at the zeros of sin(a x), but the result or a new integrand divides
by 0 there. -/
def rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate : CalculusRule := {rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction with
  id := rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction.id ++ "Nondegenerate"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0), .ne (.var "c") (.int 0), .ne (.var "a") (.int 0), .ne (.var "d") (.int 0)]
  excluded := [(.app1 .sin (.app2 .mul (.var "a") (.var "x")))]}

/-- The heads `rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate` uses, with their registered meanings. -/
def rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate.heads : List HeadSemantics := []

theorem rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app1 .sin (.app2 .mul (.var "a") (.var "x"))) (.int (-1)))) rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate.body)
      rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate.result rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate, rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  obtain rfl : d = -(a * c) := by linear_combination hq1
  obtain ⟨H4, H5⟩ := hF
  have hn1 : a * I.cos (a * x) * x - I.sin (a * x) ≠ 0 := fun h => H5 (by linear_combination (c ^ 2 * (a * I.cos (a * x) * x - I.sin (a * x))) * h)
  have hn2 : a * (-(a * c)) * I.sin (a * x) * (c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x)) ≠ 0 := by
    rw [show a * (-(a * c)) * I.sin (a * x) * (c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x)) = I.sin (a * x) * a ^ 2 * c ^ 2 * (a * I.cos (a * x) * x - I.sin (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (pow_ne_zero _ H2)) (pow_ne_zero _ H1)) (hn1)
  refine ⟨pow_ne_zero _ (H4), ⟨hn2, pow_ne_zero _ (H3)⟩, ?_⟩
  have hn3 : c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x) ≠ 0 := by
    rw [show c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x) = (-1) * c * (a * I.cos (a * x) * x - I.sin (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)
  generalize I.sin (a * x) = X1 at *
  generalize I.cos (a * x) = X2 at *
  generalize eD1 : c * X1 + (-(a * c)) * x * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate.conditions rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate.body [(.app1 .sin (.app2 .mul (.var "a") (.var "x")))] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  have h0 : env "a" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate, rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReduction])
  refine (L.fn.eventually_sin_linear_ne_zero 0 h0 t).mono fun v hv => ?_
  exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by simp [TermIsDefined]), by
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simpa [exprValue] using hv⟩

theorem rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate.heads rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate.heads], fun E _ => ⟨rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate_excluded_points_isolated (InterpretationLaws.realWithHeads E),
    ((rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate.heads rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate.heads], fun E _ => ⟨rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate_excluded_points_isolated (InterpretationLaws.complexWithHeads E),
    ((rubi04_07_09Rule080XSquaredOverSquareOfSumOfSinAndXReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end

end OSR.Rubi
