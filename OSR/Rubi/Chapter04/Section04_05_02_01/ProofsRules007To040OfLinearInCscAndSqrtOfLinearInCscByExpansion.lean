module

public import OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules013To015OfLinearInCsc -- shake: keep (proof discovery)
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules016To019OfLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules022To025OfLinearInCscByExpansion
public import OSR.Rubi.Chapter04.Section04_05_02_01.ProofsRules027To046
public import OSR.Toolkit.TrigonometricRadicands
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.5.2.1: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.conditions rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.body rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.result
      rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  refine ⟨by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  ring1

theorem rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion_holds_real : rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate.conditions rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate.body rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate.result
      rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  field_simp
  ring1

theorem rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate_holds_real : rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate_holds_complex : rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule017LinearInCscOverLinearInCscReductionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.conditions rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.body rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.result
      rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  have r0 : I.root (0 : 𝕜) 2 = 0 := by simpa using L.root_sq 0 L.root_zero
  have a0 : a ≠ 0 := by
    rintro rfl
    obtain rfl : b = 0 := by simpa using (by tauto : (0 : 𝕜) ^ 2 - b ^ 2 = 0)
    exact absurd (by tauto) (by simpa [r0] using hF)
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion_holds_real : rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule018LinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion.conditions rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion.body rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion.result
      rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  refine ⟨by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  ring1

theorem rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion_holds_real : rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule019LinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : TrigLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.conditions rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.body rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.result
      rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds.1
  simp only [rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, ExcludedExpressionsNonzero] at hN hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have h0 := L.add_mul_csc_linear_ne_zero (by tauto) (hN.mono fun y hy => (by tauto : I.rootDefined (a + b * I.fn .csc (e + f * y)) 2)) (by tauto)
    (by tauto)
  have hr := L.root_ne_zero (by tauto) h0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hN
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have k1 : c + σ * d ≠ 0 := by rw [mul_comm σ]; assumption
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate_holds_real : rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate_holds_of_laws TrigLawsNearPoint.real

theorem rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate_holds_complex : rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule024SqrtOfLinearInCscOverLinearInCscExpansionNondegenerate_holds_of_laws TrigLawsNearPoint.complex

theorem rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.body rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.result
      rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have r0 : I.root (0 : 𝕜) 2 = 0 := by simpa using L.root_sq 0 L.root_zero
  have c0 : c ≠ 0 := by
    rintro rfl
    obtain rfl : d = 0 := by simpa using (by tauto : (0 : 𝕜) ^ 2 - d ^ 2 = 0)
    exact absurd (by tauto) (by simpa [r0] using hF)
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  have q2 := L.root_sq (c + d * σ) (by assumption)
  generalize I.root (c + d * σ) 2 = r2 at *
  field_simp
  simp only [q1, q2]
  ring1

theorem rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_real : rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule032SqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewriting.conditions rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewriting.body rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewriting.result
      rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewriting, rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewritingCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨-, ⟨m, rfl⟩, ⟨n, rfl⟩, -⟩ := hc
  simp only [← Int.cast_add, L.pow_int_defined_iff_ne_zero, L.pow_int] at hF ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have S0 := L.fn.csc_ne _ h1
  simp only [L.fn.csc_eq] at h2 h4 ⊢
  have e1 : a + b * (I.sin (e + f * x))⁻¹ = (b + a * I.sin (e + f * x)) * (I.sin (e + f * x))⁻¹ := by
    field_simp
    ring
  have e2 : c + d * (I.sin (e + f * x))⁻¹ = (d + c * I.sin (e + f * x)) * (I.sin (e + f * x))⁻¹ := by
    field_simp
    ring
  rw [e1] at h2 ⊢
  rw [e2] at h4 ⊢
  have h5 := zpow_ne_zero m S0
  have h6 := zpow_ne_zero n S0
  refine ⟨⟨⟨left_ne_zero_of_mul h2, left_ne_zero_of_mul h4⟩, S0, zpow_ne_zero _ S0⟩, ?_⟩
  rw [mul_zpow, mul_zpow, inv_zpow, inv_zpow, zpow_add₀ S0]
  field_simp

theorem rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewriting_holds_real : rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewriting_holds_complex : rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule040TwoPowersOfLinearInCscRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.conditions rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.body rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.result rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))) 1 H8
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 2 * n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))) (hn1)
  refine ⟨⟨⟨H9, hr1⟩, H9, H10⟩, ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H9, H10⟩, ⟨H9, hr1⟩, hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H9 rfl, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) * (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H7)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * b * I.fn .csc (e + f * x))) / I.root (a + b * I.fn .csc (e + f * x)) 2) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * I.fn .csc (e + f * x) ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) * (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) hq2 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn3 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx3 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) * (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_01Rule007ThreeHalvesPowerOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
