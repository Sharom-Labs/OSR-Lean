module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules039To048WithPowersOfCscAndLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To016WithPowersOfCscAndLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules051To066WithPowersOfCscAndLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.TrigonometricRadicands
import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRule054CscCubedTimesPowerOfLinearInCscReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRule076OneOverProductOfCscAndSqrtOfLinearInCscReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules052To053OfCscSquaredByExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules055To056OfPowerOfLinearInCscByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules057To058OfPowerOfLinearInCscAndCscPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules059To061OfPowerOfLinearInCscAndCscPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules062To064WithPowersOfCscAndLinearInCsc -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules065To070WithPowersOfCscAndLinearInCsc -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules071To073OfSqrtOfLinearInCsc -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules074To075OfSqrtOfLinearInCsc -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.5.1.2: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction.conditions rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction.body rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction.result rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 1 (by decide) Ho1' Ho1' (by push_cast; linear_combination (2) * h0)) (fun Ho1' => (by norm_num : (1 / 2 : 𝕜) ≠ 0) (by linear_combination h0 - (1) * Ho1'))
  have hn2 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn1)
  have hn3 : b * (m + 1) ≠ 0 := by
    rw [show b * (m + 1) = b * (m + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H6, H6, H7⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H5)), H6, H7⟩, hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H5)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x) * m + b * I.fn .csc (e + f * x))) / ((m + 1) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H5)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * I.fn .csc (e + f * x) * m) / (b * (m + 1) * (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule012CscSquaredTimesPowerOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReduction.conditions rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReduction.body rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReduction.result rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.fn .csc (e + f * x)) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : m + 2 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 3 (by decide) Ho1' Ho1' (by push_cast; linear_combination (2) * h0)) (fun Ho1' => (by norm_num : (3 / 2 : 𝕜) ≠ 0) (by linear_combination h0 - (1) * Ho1'))
  have hn2 : b * f * (m + 2) ≠ 0 := by
    rw [show b * f * (m + 2) = b * f * (m + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H1)) (hn1)
  have hn3 : b * (m + 2) ≠ 0 := by
    rw [show b * (m + 2) = b * (m + 2) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨⟨H6, H6, H7⟩, H6⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H5)), H6, hp1.1⟩, hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H5)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .csc (e + f * x)) m * (a + b * I.fn .csc (e + f * x) * m + 2 * b * I.fn .csc (e + f * x))) / (b * (m + 2))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H5)) ?_
  have hn4 : m + 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize eD1 : m + 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule014CscCubedTimesPowerOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.conditions rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.body rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.result
      rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨-, b0⟩ := hc
  obtain ⟨h1, -, h2⟩ := hF
  have S0 := L.fn.csc_ne _ h1
  simp only [L.fn.csc_eq] at h2 ⊢
  have h3 : a + b * (I.sin (e + f * x))⁻¹ =
      (1 + a * b⁻¹ * I.sin (e + f * x)) * (b * (I.sin (e + f * x))⁻¹) := by
    field_simp
    ring
  rw [h3] at h2 ⊢
  have h4 := left_ne_zero_of_mul h2
  refine ⟨⟨b0, h4⟩, b0, ?_⟩
  generalize 1 + a * b⁻¹ * I.sin (e + f * x) = u at *
  field_simp

theorem rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate_holds_real : rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate_holds_complex : rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule046CscOverLinearInCscRewritingNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.conditions rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.body rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.result
      rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  refine ⟨by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  ring1

theorem rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion_holds_real : rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting.conditions rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting.body rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting.result rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting)) rfl (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hc1 : PowerHasValue P (d ^ 2) 2⁻¹ _ := (PowerHasValue.of (Mo.sq 2⁻¹ (u := d) H2)).congr (by first | ring1 | (field_simp <;> ring))
  have hm1 : PowerHasValue P (d * I.sin (e + f * x)) 2⁻¹ _ := (Mo.mul (Mo.inv (PowerHasValue.of (L.root_pow _ 2⁻¹ H7 (mul_ne_zero (H2) ((L.fn.csc_ne_zero H6)))))) hc1).congr (by have hz0 : d ≠ 0 := H2; have hz1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H6); simp only [L.fn.csc_eq]; first | ring1 | (field_simp <;> ring))
  have hr1 : I.rootDefined (d * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 hm1.1 (by norm_num)
  have hn1 : b + a * I.sin (e + f * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.sin (e + f * x) = 0 => (L.fn.add_mul_sin_ne_zero_of_csc (a := a) (b := b) (u := e + f * x) (L.fn.csc_ne _ H6) H9) (by linear_combination h)) (by linear_combination h)
  refine ⟨⟨hr1, hn1⟩, ⟨⟨⟨hr1, H8, H7⟩, H2⟩, fun _ => mul_ne_zero (H2) ((L.fn.csc_ne _ H6)), fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl, fun _ => mul_ne_zero (H2) ((L.fn.csc_ne_zero H6))⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((-(f * ψ * I.root (d * I.fn .csc (e + f * x)) 2 * I.root (d * I.sin (e + f * x)) 2)) / (2 * d)) (L.fn.cot_csc (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(I.root (d * I.fn .csc (e + f * x)) 2 * (a ^ 2 * I.cos (e + f * x) * I.fn .csc (e + f * x) ^ 2 * f * I.sin (e + f * x) * ψ * I.root (d * I.sin (e + f * x)) 2 + a * b * I.cos (e + f * x) * I.fn .csc (e + f * x) ^ 3 * f * I.sin (e + f * x) * ψ * I.root (d * I.sin (e + f * x)) 2 + a * b * I.cos (e + f * x) * I.fn .csc (e + f * x) ^ 2 * f * ψ * I.root (d * I.sin (e + f * x)) 2 + 2 * a * I.fn .csc (e + f * x) * d * I.sin (e + f * x) - 2 * a * I.fn .csc (e + f * x) * I.root (d * I.sin (e + f * x)) 2 ^ 2 + 2 * a * d + b ^ 2 * I.cos (e + f * x) * I.fn .csc (e + f * x) ^ 3 * f * ψ * I.root (d * I.sin (e + f * x)) 2 - 2 * b * I.fn .csc (e + f * x) ^ 2 * I.root (d * I.sin (e + f * x)) 2 ^ 2 + 2 * b * I.fn .csc (e + f * x) * d))) / (2 * I.fn .csc (e + f * x) * d * I.sin (e + f * x) * (a + b * I.fn .csc (e + f * x)) * (a * I.sin (e + f * x) + b))) (L.fn.sin_csc (e + f * x)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((I.root (d * I.fn .csc (e + f * x)) 2) / (I.fn .csc (e + f * x) * d * I.sin (e + f * x) * (a * I.sin (e + f * x) + b))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((I.root (d * I.fn .csc (e + f * x)) 2) / (I.fn .csc (e + f * x) * I.sin (e + f * x) * (a * I.sin (e + f * x) + b))) (L.fn.sin_csc (e + f * x)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H6)
  rw [show a * I.sin (e + f * x) + b = b + a * I.sin (e + f * x) by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (d * X1) 2 = X2 at *
  generalize I.sin (e + f * x) = X3 at *
  generalize I.root (d * X3) 2 = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize I.fn .cot (e + f * x) = X6 at *
  generalize eD1 : b + a * X3 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting_holds_real : rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting.HoldsForAllExponents .real := rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_01_02Rule067OneOverProductOfSqrtCscAndLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule067OneOverProductOfSqrtCscAndLinearInCscExpansion.conditions rubi04_05_01_02Rule067OneOverProductOfSqrtCscAndLinearInCscExpansion.body rubi04_05_01_02Rule067OneOverProductOfSqrtCscAndLinearInCscExpansion.result
      rubi04_05_01_02Rule067OneOverProductOfSqrtCscAndLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule067OneOverProductOfSqrtCscAndLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  have S0 : I.fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero (L.fn.csc_ne _ (by tauto))
  have d0 : d ≠ 0 := by tauto
  have h32 := L.pow_eq_of_half_integer_exponent (v := d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) 1 (L.root_pow _ _ (by tauto) (mul_ne_zero d0 S0))
    (by push_cast; linear_combination L.fn.half) rfl
  rw [zpow_one] at h32
  have h33 := L.root_ne_zero (u := d * I.fn .csc (e + f * x)) (by tauto) (mul_ne_zero d0 S0)
  rw [h32.2]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (d * σ) (by assumption)
  generalize I.root (d * σ) 2 = r1 at *
  field_simp
  simp only [q1]
  ring1

theorem rubi04_05_01_02Rule067OneOverProductOfSqrtCscAndLinearInCscExpansion_holds_real : rubi04_05_01_02Rule067OneOverProductOfSqrtCscAndLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule067OneOverProductOfSqrtCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule067OneOverProductOfSqrtCscAndLinearInCscExpansion_holds_complex : rubi04_05_01_02Rule067OneOverProductOfSqrtCscAndLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule067OneOverProductOfSqrtCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_01_02Rule069SqrtOfLinearInCscTimesSqrtCscExpansion_holds_of_laws [CharZero 𝕜] (L : TrigLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule069SqrtOfLinearInCscTimesSqrtCscExpansion.conditions rubi04_05_01_02Rule069SqrtOfLinearInCscTimesSqrtCscExpansion.body rubi04_05_01_02Rule069SqrtOfLinearInCscTimesSqrtCscExpansion.result
      rubi04_05_01_02Rule069SqrtOfLinearInCscTimesSqrtCscExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds.1
  simp only [rubi04_05_01_02Rule069SqrtOfLinearInCscTimesSqrtCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff, ExcludedExpressionsNonzero] at hN hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d at *
  have h0 := L.add_mul_csc_linear_ne_zero (by tauto) (hN.mono fun y hy => (by tauto : I.rootDefined (a + b * I.fn .csc (e + f * y)) 2)) (by tauto)
    (by tauto)
  have hr := L.root_ne_zero (by tauto) h0
  have S0 : I.fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero (L.fn.csc_ne _ (by tauto))
  have d0 : d ≠ 0 := by tauto
  have h32 := L.pow_eq_of_half_integer_exponent (v := d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) 1 (L.root_pow _ _ (by tauto) (mul_ne_zero d0 S0))
    (by push_cast; linear_combination L.fn.half) rfl
  rw [zpow_one] at h32
  have h33 := L.root_ne_zero (u := d * I.fn .csc (e + f * x)) (by tauto) (mul_ne_zero d0 S0)
  rw [h32.2]
  refine ⟨by tauto, by tauto, ?_⟩
  clear hN
  generalize I.fn .csc (e + f * x) = σ at *
  casesm* _ ∧ _
  have q1 := L.root_sq (a + b * σ) (by assumption)
  generalize I.root (a + b * σ) 2 = r1 at *
  have q2 := L.root_sq (d * σ) (by assumption)
  generalize I.root (d * σ) 2 = r2 at *
  field_simp
  simp only [q1, q2]

theorem rubi04_05_01_02Rule069SqrtOfLinearInCscTimesSqrtCscExpansion_holds_real : rubi04_05_01_02Rule069SqrtOfLinearInCscTimesSqrtCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule069SqrtOfLinearInCscTimesSqrtCscExpansion_holds_of_laws TrigLawsNearPoint.real

theorem rubi04_05_01_02Rule069SqrtOfLinearInCscTimesSqrtCscExpansion_holds_complex : rubi04_05_01_02Rule069SqrtOfLinearInCscTimesSqrtCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_02Rule069SqrtOfLinearInCscTimesSqrtCscExpansion_holds_of_laws TrigLawsNearPoint.complex

end OSR.Rubi
