module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules043To058WithExpansionsInTanOrCot
public import OSR.Toolkit.TrigonometricRadicands
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.3.2.1: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansion_holds_of_laws [CharZero 𝕜] (L : TrigLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansion.conditions rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansion.body rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansion.result
      rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds.1
  simp only [rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, ExcludedExpressionsNonzero] at hN hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have h0 := L.add_mul_tan_linear_ne_zero (by tauto) (hN.mono fun y hy => (by tauto : I.rootDefined (a + b * I.tan (e + f * y)) 2)) (fun hb => absurd hb (by tauto))
    (by tauto)
  have hr := L.root_ne_zero (by tauto) h0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hN
  generalize I.tan (e + f * x) = τ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * τ) (by assumption)
  generalize I.root (a + b * τ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansion_holds_real : rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansion.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansion_holds_of_laws TrigLawsNearPoint.real

theorem rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansion_holds_complex : rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansion_holds_of_laws TrigLawsNearPoint.complex

theorem rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : TrigLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansionListCopy.conditions rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansionListCopy.body rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansionListCopy.result
      rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansionListCopy.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds.1
  simp only [rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, ExcludedExpressionsNonzero] at hN hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have h0 := L.add_mul_tan_linear_ne_zero (by tauto) (hN.mono fun y hy => (by tauto : I.rootDefined (a + b * I.tan (e + f * y)) 2)) (fun hb => absurd hb (by tauto))
    (by tauto)
  have hr := L.root_ne_zero (by tauto) h0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hN
  generalize I.tan (e + f * x) = τ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * τ) (by assumption)
  generalize I.root (a + b * τ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansionListCopy_holds_real : rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansionListCopy.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansionListCopy_holds_of_laws TrigLawsNearPoint.real

theorem rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansionListCopy_holds_complex : rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule053SqrtOfLinearInTanOverLinearInTanExpansionListCopy_holds_of_laws TrigLawsNearPoint.complex

end OSR.Rubi
