module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.3.2 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReduction` with a change: the point x = 0 is left out (`excluded`: x). Without it: the integrand
has a finite value at x = 0, but the result or a new integrand divides by 0 there. -/
def rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate : CalculusRule := {rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReduction with
  id := rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReduction.id ++ "Nondegenerate"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
  excluded := [(.var "x")]}

/-- The heads `rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate` uses, with their registered meanings. -/
def rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.var "x") (.int (-1)))) rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate.body)
      rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate.result rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate, rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  replace H4 := H4.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 4) (e := 1 * 4⁻¹) (r := P.pow (a + b * x ^ 4) (5 * 4⁻¹) * (a + b * x ^ 4)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x ^ 4) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 4) (5 * 4⁻¹) * ((a + b * x ^ 4) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨Or.inr hp1.1, mul_ne_zero (pow_ne_zero _ (H3)) (mul_ne_zero (H5) (inv_ne_zero ((L.pow.ne_zero _ _ H4))))⟩, ⟨⟨Or.inr hp1.1, mul_ne_zero (mul_ne_zero (H2) (H3)) (mul_ne_zero (H5) (inv_ne_zero ((L.pow.ne_zero _ _ H4))))⟩, H2⟩, ?_⟩
  have hx1 : a + b * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (a + b * x ^ 4) (5 * 4⁻¹) = X1 at *
  generalize eD1 : a + b * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate.conditions rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate.body [(.var "x")] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  refine (eventually_ne_zero_linear 0 one_ne_zero t).mono fun v hv => ?_
  exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by simp [TermIsDefined]), by
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simpa [exprValue] using hv⟩

theorem rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate.heads rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate.heads], fun E _ => ⟨rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate_excluded_points_isolated (InterpretationLaws.realWithHeads E),
    ((rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate.heads rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate.heads], fun E _ => ⟨rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate_excluded_points_isolated (InterpretationLaws.complexWithHeads E),
    ((rubi01_01_03_02Rule024XSquaredOverFractionalPowerOfQuarticBinomialReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReduction` with a change: the point x = 0 is left out (`excluded`: x). Without it: the integrand
has a finite value at x = 0, but the result or a new integrand divides by 0 there. -/
def rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate : CalculusRule := {rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReduction with
  id := rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReduction.id ++ "Nondegenerate"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
  excluded := [(.var "x")]}

/-- The heads `rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate` uses, with their registered meanings. -/
def rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.var "x") (.int (-1)))) rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate.body)
      rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate.result rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate, rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  replace H4 := H4.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 4) (e := 3 * 4⁻¹) (r := (P.pow (a + b * x ^ 4) (1 * 4⁻¹))⁻¹ * (a + b * x ^ 4)) (-1) 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x ^ 4) (e := 3 * 4⁻¹ + -1) (r := (P.pow (a + b * x ^ 4) (1 * 4⁻¹))⁻¹) (-1) 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨Or.inr H4, mul_ne_zero (pow_ne_zero _ (H3)) (H5)⟩, ⟨⟨Or.inr hp1.1, mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)⟩, mul_ne_zero (by norm_num) (H2)⟩, ?_⟩
  generalize P.pow (a + b * x ^ 4) (1 * 4⁻¹) = X1 at *
  field_simp
  ring

theorem rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate.conditions rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate.body [(.var "x")] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  refine (eventually_ne_zero_linear 0 one_ne_zero t).mono fun v hv => ?_
  exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by simp [TermIsDefined]), by
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simpa [exprValue] using hv⟩

theorem rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate.heads rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate.heads], fun E _ => ⟨rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate_excluded_points_isolated (InterpretationLaws.realWithHeads E),
    ((rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate.heads rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate.heads], fun E _ => ⟨rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate_excluded_points_isolated (InterpretationLaws.complexWithHeads E),
    ((rubi01_01_03_02Rule054XSquaredOverFourthRootOfQuarticBinomialReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end

end OSR.Rubi
