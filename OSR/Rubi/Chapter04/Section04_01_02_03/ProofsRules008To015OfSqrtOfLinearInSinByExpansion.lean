module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules008To013WithPowersOfSinAndLinearInSinByExpansion
public import OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules015To021WithPowersOfSinAndLinearInSin -- shake: keep (proof discovery)
public import OSR.Toolkit.TrigonometricRadicands
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.2.3: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.conditions rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.body rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.result
      rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.sin (e + f * x) = s at *
  casesm* _ ∧ _
  have q1 := L.root_sq (g * s) (by assumption)
  generalize I.root (g * s) 2 = r1 at *
  have q2 := L.root_sq (a + b * s) (by assumption)
  generalize I.root (a + b * s) 2 = r2 at *
  field_simp
  simp only [q1, q2]
  ring1

theorem rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_real : rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_03Rule011OneOverProductOfSqrtSinAndSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.conditions rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.body rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.result
      rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hc.1 (by linear_combination -hc.2.2)
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.sin (e + f * x) = s at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * s) (by assumption)
  generalize I.root (a + b * s) 2 = r1 at *
  have q2 := L.root_sq (c + d * s) (by assumption)
  generalize I.root (c + d * s) 2 = r2 at *
  field_simp
  simp only [q1, q2]
  ring1

theorem rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion_holds_real : rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion_holds_complex : rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_03Rule015SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : TrigLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.conditions rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.body rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.result
      rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds.1
  simp only [rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, ExcludedExpressionsNonzero] at hN hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have h0 := L.add_mul_sin_linear_ne_zero (hN.mono fun y hy => (by tauto : I.rootDefined (a + b * I.sin (e + f * y)) 2)) (by tauto)
    (by tauto)
  have hr := L.root_ne_zero (by tauto) h0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hN
  generalize I.sin (e + f * x) = s at *
  casesm* _ ∧ _
  have k1 : c + s * d ≠ 0 := by rw [mul_comm s]; assumption
  have q1 := L.root_sq (a + b * s) (by assumption)
  generalize I.root (a + b * s) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate_holds_real : rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate_holds_of_laws TrigLawsNearPoint.real

theorem rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_03Rule008SqrtOfLinearInSinOverProductOfSinAndLinearInSinExpansionNondegenerate_holds_of_laws TrigLawsNearPoint.complex

end OSR.Rubi
