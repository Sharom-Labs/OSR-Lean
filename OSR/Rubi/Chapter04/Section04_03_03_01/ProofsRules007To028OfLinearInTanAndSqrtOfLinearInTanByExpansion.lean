module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigonometricRadicands
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.3.3.1: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_of_laws [CharZero 𝕜] (L : TrigLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.conditions rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.body rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.result
      rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds.1
  simp only [rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, ExcludedExpressionsNonzero] at hN hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "A" = A, env "B" = B, env "a" = a, env "b" = b at *
  have h0 := L.add_mul_tan_linear_ne_zero (by tauto) (hN.mono fun y hy => (by tauto : I.rootDefined (c + d * I.tan (e + f * y)) 2)) (fun hb => absurd hb (by tauto))
    (by tauto)
  have hr := L.root_ne_zero (by tauto) h0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hN
  generalize I.tan (e + f * x) = τ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (c + d * τ) (by assumption)
  generalize I.root (c + d * τ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_real : rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.HoldsForAllExponents .real :=
  rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_of_laws TrigLawsNearPoint.real

theorem rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_complex : rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_holds_of_laws TrigLawsNearPoint.complex

theorem rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : TrigLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansionListCopy.conditions rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansionListCopy.body rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansionListCopy.result
      rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansionListCopy.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds.1
  simp only [rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, ExcludedExpressionsNonzero] at hN hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "A" = A, env "B" = B, env "a" = a, env "b" = b at *
  have h0 := L.add_mul_tan_linear_ne_zero (by tauto) (hN.mono fun y hy => (by tauto : I.rootDefined (c + d * I.tan (e + f * y)) 2)) (fun hb => absurd hb (by tauto))
    (by tauto)
  have hr := L.root_ne_zero (by tauto) h0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hN
  generalize I.tan (e + f * x) = τ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (c + d * τ) (by assumption)
  generalize I.root (c + d * τ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansionListCopy_holds_real : rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansionListCopy.HoldsForAllExponents .real :=
  rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansionListCopy_holds_of_laws TrigLawsNearPoint.real

theorem rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansionListCopy_holds_complex : rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_03_01Rule026SqrtOfLinearInTanTimesLinearInTanOverLinearInTanExpansionListCopy_holds_of_laws TrigLawsNearPoint.complex

theorem rubi04_03_03_01Rule028SqrtOfLinearInTanTimesLinearInTanOverSqrtOfLinearInTanExpansion_holds_of_laws [CharZero 𝕜] (L : TrigLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule028SqrtOfLinearInTanTimesLinearInTanOverSqrtOfLinearInTanExpansion.conditions rubi04_03_03_01Rule028SqrtOfLinearInTanTimesLinearInTanOverSqrtOfLinearInTanExpansion.body rubi04_03_03_01Rule028SqrtOfLinearInTanTimesLinearInTanOverSqrtOfLinearInTanExpansion.result
      rubi04_03_03_01Rule028SqrtOfLinearInTanTimesLinearInTanOverSqrtOfLinearInTanExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds.1
  simp only [rubi04_03_03_01Rule028SqrtOfLinearInTanTimesLinearInTanOverSqrtOfLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, ExcludedExpressionsNonzero] at hN hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "A" = A, env "B" = B, env "c" = c, env "d" = d at *
  have h0 := L.add_mul_tan_linear_ne_zero (by tauto) (hN.mono fun y hy => (by tauto : I.rootDefined (a + b * I.tan (e + f * y)) 2)) (fun hb => absurd hb (by tauto))
    (by tauto)
  have hr := L.root_ne_zero (by tauto) h0
  refine ⟨by tauto, ?_⟩
  clear hN
  generalize I.tan (e + f * x) = τ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * τ) (by assumption)
  generalize I.root (a + b * τ) 2 = r1 at *
  have q2 := L.root_sq (c + d * τ) (by assumption)
  generalize I.root (c + d * τ) 2 = r2 at *
  field_simp
  simp only [q1, q2]
  ring1

theorem rubi04_03_03_01Rule028SqrtOfLinearInTanTimesLinearInTanOverSqrtOfLinearInTanExpansion_holds_real : rubi04_03_03_01Rule028SqrtOfLinearInTanTimesLinearInTanOverSqrtOfLinearInTanExpansion.HoldsForAllExponents .real :=
  rubi04_03_03_01Rule028SqrtOfLinearInTanTimesLinearInTanOverSqrtOfLinearInTanExpansion_holds_of_laws TrigLawsNearPoint.real

theorem rubi04_03_03_01Rule028SqrtOfLinearInTanTimesLinearInTanOverSqrtOfLinearInTanExpansion_holds_complex : rubi04_03_03_01Rule028SqrtOfLinearInTanTimesLinearInTanOverSqrtOfLinearInTanExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_03_01Rule028SqrtOfLinearInTanTimesLinearInTanOverSqrtOfLinearInTanExpansion_holds_of_laws TrigLawsNearPoint.complex

theorem rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction.conditions rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction.body rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction.result rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, Ho1, Ho2, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.tan (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow (a + b * I.tan (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + n ≠ 0 := fun h0 => Ho2.elim (fun Ho2' => O.combination _ _ _ _ 1 1 0 (by decide) Ho2' Ho1 (by push_cast; linear_combination (1) * h0)) (fun Ho2' => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1 (by push_cast; linear_combination (1) * (h0 - (1) * Ho2')))
  have hn2 : d * f * (m + n) ≠ 0 := by
    rw [show d * f * (m + n) = d * f * (m + n) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H4)) (hn1)
  have hn3 : d * (m + n) ≠ 0 := by
    rw [show d * (m + n) = d * (m + n) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨H12, hp1.1⟩, H12, H11⟩, H12⟩, ⟨⟨⟨⟨⟨H12, hp1.1⟩, H12, hp2.1⟩, hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H12 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H12 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan (e + f * x)) n * B * (c + d * I.tan (e + f * x)) * (m - 1)) / (d * (m + n) * (a + b * I.tan (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : m + n ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_complex : rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
