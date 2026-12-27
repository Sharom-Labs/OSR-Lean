module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules051To066WithPowersOfCscAndLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
public import OSR.Toolkit.CosecantReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion.conditions rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion.body rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion.result rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 3 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d * I.fn .csc (e + f * x)) (e := 5 * 2⁻¹) (r := I.root
      (d * I.fn .csc (e + f * x)) 2 * (d * I.fn .csc (e + f * x)) ^ 2) 2 H7
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (d * I.fn .csc (e + f * x)) 2 * (d * I.fn .csc (e + f * x))) 1 (L.root_pow _ _ hr1
      (L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H8, Or.inr hp2.1⟩, ⟨H8, Or.inr hp2.1⟩, H8, H9⟩, ⟨H5, H5⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (d * X1) 2 = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion_holds_real : rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion_holds_complex : rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule065CscToFiveHalvesOverLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction.conditions rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction.body rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction.result rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 3) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 3)⁻¹) 1 (-3) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 3 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 4)⁻¹) 1 (-4) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : n - 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : b * f * (n + -1 * 2) ≠ 0 := by
    rw [show b * f * (n + -1 * 2) = (n - 2) * b * f by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H5)) (H3)
  have hn3 : b * (n + -1 * 2) ≠ 0 := by
    rw [show b * (n + -1 * 2) = (n - 2) * b by ring]
    exact mul_ne_zero (hn1) (H5)
  refine ⟨⟨⟨⟨H8, hp1.1⟩, H8, H8⟩, H8, H9⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H8, hp1.1⟩,
      hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) n) / (b * I.fn .csc (e + f * x) ^ 3))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hn4 : n + -1 * 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize eD1 : n + -1 * 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction_holds_real : rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction_holds_complex : rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule066CscPowerOverLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction.conditions rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction.body rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction.result rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 2
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' =>
      (by norm_num : (-2 : 𝕜) ≠ 0) (by linear_combination h0 - (-2) * Ho1'))
  have hn2 : a * f * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show a * f * ((k1 : 𝕜) / 2) = (a * f * (k1 : 𝕜)) / (2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H3)) (hn1)) (by norm_num)
  have hn3 : a * d * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show a * d * ((k1 : 𝕜) / 2) = (a * d * (k1 : 𝕜)) / (2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H2)) (hn1)) (by norm_num)
  refine ⟨⟨⟨⟨H8, hp2.1⟩, H8, H9⟩, H8, H8⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H6)), H8, H7⟩, hn2⟩,
      hn3⟩, fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H6)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * ((k1 : 𝕜) + 2))) /
      (a * (k1 : 𝕜))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction_holds_real : rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction_holds_complex : rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule068CscPowerOverLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction.conditions rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction.body rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r :=
      P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1
      (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1
      (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.ne_zero a b e f x H4 hn3
      (L.fn.csc_ne _ H6)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
          (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn7 : (k1 : 𝕜) - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn8 : f * (2 * ((k1 : 𝕜) / 2) + -1 * 1) ≠ 0 := by
    rw [show f * (2 * ((k1 : 𝕜) / 2) + -1 * 1) = ((k1 : 𝕜) - 1) * f by (field_simp <;> ring)]
    exact mul_ne_zero (hn7) (H4)
  have hn9 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨⟨⟨H8, hp3.1⟩, H8, H8⟩, ⟨H8, H7⟩, (L.root_ne_zero H7 hn5)⟩, ⟨⟨⟨⟨⟨H8, H7⟩, H8, hp1.1⟩, hn8⟩,
      hn9⟩, ⟨fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl, fun _ => hn5⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * I.cos
      (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a *
      (k1 : 𝕜) - 2 * a + b * I.fn .csc (e + f * x) * (k1 : 𝕜) - b * I.fn .csc (e + f * x))) /
      (((k1 : 𝕜) - 1) * I.fn .csc (e + f * x) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_csc
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * I.root
      (a + b * I.fn .csc (e + f * x)) 2) / (((k1 : 𝕜) - 1) * I.fn .csc (e + f * x))) (L.fn.sin_csc
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a * (k1 : 𝕜) - 2 * a + b * I.fn .csc (e + f * x) *
      (k1 : 𝕜) - b * I.fn .csc (e + f * x))) / (((k1 : 𝕜) - 1) * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cos_sq_eq_one_sub_inv_csc_sq (e + f * x)) ?_
  have hs1 := L.root_sq _ H7
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (a * I.fn .csc
      (e + f * x) ^ 2 + a * (k1 : 𝕜) - 4 * a + b * I.fn .csc (e + f * x) *
      (k1 : 𝕜) - 3 * b * I.fn .csc (e + f * x)))) / (((k1 : 𝕜) - 1) * I.root (a + b * I.fn .csc
      (e + f * x)) 2 * I.fn .csc (e + f * x) ^ 2 * (a + b * I.fn .csc (e + f * x)))) hs1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H7 hn5)
  rw [show (k1 : 𝕜) - 1 = 2 * ((k1 : 𝕜) / 2) + -1 * 1 by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.sin (e + f * x) = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize I.fn .cot (e + f * x) = X6 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.complex .complex .complex

end

end OSR.Rubi
