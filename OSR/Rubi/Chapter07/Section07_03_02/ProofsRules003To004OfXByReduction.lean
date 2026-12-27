module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules003To024
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanLogarithm
import OSR.Toolkit.ArctanPowers
import OSR.Toolkit.ArctanhOfFunction
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.CutResultSeveral
import OSR.Toolkit.LogAbs
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: powers of `a + b arctanh(c x)` over `x`, by parts

The factor `2 arctanh(1 - 2/(1 - c x))` has the derivative `1/x`. Over ℝ it has a value on one side of 0 only, and the real
forms have `ln|x|` instead. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi07_03_02Rule003PowerOfLinearInArctanhOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule003PowerOfLinearInArctanhOverXReduction.heads rubi07_03_02Rule003PowerOfLinearInArctanhOverXReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_02Rule003PowerOfLinearInArctanhOverXReduction.heads])
    (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_02Rule003PowerOfLinearInArctanhOverXReduction] at hc ht
      read_rule at hc ht ⊢
      have c0 : ¬env "c" = 0 := hc
      have h1 := (hasDerivAt_id' t).const_mul (-1 * env "c")
      exact ⟨_, h1, by simpa using c0⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_02Rule003PowerOfLinearInArctanhOverXReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_02Rule003PowerOfLinearInArctanhOverXReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    obtain ⟨⟨hT, hw⟩, x0⟩ := ht
    have hI : HasDerivAt (fun v => -1 * env "c" * v) (-1 * env "c") t := by simpa using (hasDerivAt_id' t).const_mul (-1 * env "c")
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have y1 : ¬1 + -1 * (env "c" * t) ^ 2 = 0 := one_sub_sq_ne_zero_of_arctanh_defined ic hT
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by linear_combination h)
    obtain ⟨k1, k2, k3⟩ := arctanh_moebius E hI hcut
    have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
    obtain ⟨w1, e1⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := ((hasDerivAt_arctanh_comp ic dl hT).const_mul (env "b")).const_add (env "a")
    have hB := (((L.pow.deriv _ _ hw).comp t dA).const_mul 2).fun_mul k3
    simp only [m2]
    refine ⟨_, fun _ => -2 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
      ring
    · repeat' first | assumption | apply And.intro
    · repeat' first | assumption | apply And.intro
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExtension.complexWithHeads E).pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") = N at *
      generalize env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t) = W at *
      rw [mul_pow] at y1 ⊢
      field_simp
      ring

/-- `rubi07_03_02Rule003PowerOfLinearInArctanhOverXReduction` over ℝ, with `ln|x|` for the factor whose derivative is `1/x`. -/
def rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionRealForm : CalculusRule := {rubi07_03_02Rule003PowerOfLinearInArctanhOverXReduction with
  id := rubi07_03_02Rule003PowerOfLinearInArctanhOverXReduction.id ++ "RealForm"
  result := .app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.var "x")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))]
  conditions := []
  offCutComplex := []}

/-- The heads `rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionRealForm` uses. -/
noncomputable def rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionRealForm.heads : List HeadSemantics := []

theorem rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionRealForm.heads rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionRealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env _ t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionRealForm, rubi07_03_02Rule003PowerOfLinearInArctanhOverXReduction] at ht ⊢
    read_rule at ht ⊢
    obtain ⟨⟨hT, hw⟩, x0⟩ := ht
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have y1 : ¬1 + -1 * (env "c" * t) ^ 2 = 0 := one_sub_sq_ne_zero_of_arctanh_defined ic hT
    have hl : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) := (ln_defined_abs_real E t).2 x0
    have ha : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs t := abs_defined_real E t
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by linear_combination h)
    obtain ⟨w1, e1⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := ((hasDerivAt_arctanh_comp ic dl hT).const_mul (env "b")).const_add (env "a")
    have hB := ((L.pow.deriv _ _ hw).comp t dA).fun_mul ((IsLogarithmOn.real_ln_abs E).deriv t x0)
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
    rotate_right
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExtension.realWithHeads E).pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") = N at *
      generalize env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t) = W at *
      rw [mul_pow] at y1 ⊢
      field_simp
      ring
    all_goals
      repeat' first | assumption | apply And.intro⟩

theorem rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01.heads rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01.heads])
    (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01] at hc ht
      read_rule at hc ht ⊢
      have c0 : ¬env "c" = 0 := hc
      have h1 := (hasDerivAt_id' t).const_mul (-1 * env "c")
      exact ⟨_, h1, by simpa using c0⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    obtain ⟨⟨hT, hw⟩, x0⟩ := ht
    have hI : HasDerivAt (fun v => -1 * env "c" * v) (-1 * env "c") t := by simpa using (hasDerivAt_id' t).const_mul (-1 * env "c")
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have y1 : ¬1 + -1 * (env "c" * t) ^ 2 = 0 := one_sub_sq_ne_zero_of_arctanh_defined ic hT
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by linear_combination h)
    obtain ⟨k1, k2, k3⟩ := arctanh_moebius E hI hcut
    have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
    obtain ⟨w1, e1⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := ((hasDerivAt_arctanh_comp ic dl hT).const_mul (env "b")).const_add (env "a")
    have hB := (((L.pow.deriv _ _ hw).comp t dA).const_mul 2).fun_mul k3
    simp only [m2]
    refine ⟨_, fun _ => -2 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
      ring
    · repeat' first | assumption | apply And.intro
    · repeat' first | assumption | apply And.intro
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExtension.complexWithHeads E).pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") = N at *
      generalize env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t) = W at *
      rw [mul_pow] at y1 ⊢
      field_simp
      ring

/-- `rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01` over ℝ, with `ln|x|` for the factor whose derivative is `1/x`. -/
def rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01RealForm : CalculusRule := {rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01 with
  id := rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01.id ++ "RealForm"
  result := .app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.var "x")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))]
  conditions := []
  offCutComplex := []}

/-- The heads `rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01RealForm` uses. -/
noncomputable def rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01RealForm.heads : List HeadSemantics := []

theorem rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01RealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01RealForm.heads rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01RealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01RealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env _ t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01RealForm, rubi07_03_02Rule003PowerOfLinearInArctanhOverXReductionCopyFrom07_03_01] at ht ⊢
    read_rule at ht ⊢
    obtain ⟨⟨hT, hw⟩, x0⟩ := ht
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have y1 : ¬1 + -1 * (env "c" * t) ^ 2 = 0 := one_sub_sq_ne_zero_of_arctanh_defined ic hT
    have hl : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) := (ln_defined_abs_real E t).2 x0
    have ha : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs t := abs_defined_real E t
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by linear_combination h)
    obtain ⟨w1, e1⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := ((hasDerivAt_arctanh_comp ic dl hT).const_mul (env "b")).const_add (env "a")
    have hB := ((L.pow.deriv _ _ hw).comp t dA).fun_mul ((IsLogarithmOn.real_ln_abs E).deriv t x0)
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
    rotate_right
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExtension.realWithHeads E).pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") = N at *
      generalize env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t) = W at *
      rw [mul_pow] at y1 ⊢
      field_simp
      ring
    all_goals
      repeat' first | assumption | apply And.intro⟩

theorem rubi07_03_02Rule004PowerOfLinearInArccothOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule004PowerOfLinearInArccothOverXReduction.heads rubi07_03_02Rule004PowerOfLinearInArccothOverXReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_02Rule004PowerOfLinearInArccothOverXReduction.heads])
    (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_02Rule004PowerOfLinearInArccothOverXReduction] at hc ht
      read_rule at hc ht ⊢
      have c0 : ¬env "c" = 0 := left_ne_zero_of_mul ht.1.1.1
      have h1 := (hasDerivAt_id' t).const_mul (env "c")
      exact ⟨_, h1, by simpa using c0⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_02Rule004PowerOfLinearInArccothOverXReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_02Rule004PowerOfLinearInArccothOverXReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    obtain ⟨⟨⟨u0, hT⟩, hw⟩, x0⟩ := ht
    have hI : HasDerivAt (fun v => -1 * env "c" * v) (-1 * env "c") t := by simpa using (hasDerivAt_id' t).const_mul (-1 * env "c")
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have y1 : ¬1 + -1 * (env "c" * t) ^ 2 = 0 := one_sub_sq_ne_zero_of_arctanh_inv_defined ic hT u0
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
    have g5 : 1 + -1 * env "c" * t ≠ 0 := fun h => z0 (by field_simp; linear_combination (-1 - env "c" * t) * h)
    have g4 : -1 * env "c" * t ≠ 1 := fun h => z0 (by field_simp; linear_combination (1 - env "c" * t) * h)
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by field_simp; linear_combination -h)
    obtain ⟨k1, k2, k3⟩ := arccoth_moebius E hI (by convert hcut using 1; ring) g5 g4
    have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
    obtain ⟨w1, e1⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := ((hasDerivAt_arccoth_comp ic dl u0 hT).const_mul (env "b")).const_add (env "a")
    have hB := (((L.pow.deriv _ _ hw).comp t dA).const_mul 2).fun_mul k3
    simp only [m2]
    refine ⟨_, fun _ => -2 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
      ring
    · repeat' first | assumption | apply And.intro
    · repeat' first | assumption | apply And.intro
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExtension.complexWithHeads E).pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N at *
      generalize env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹ = W at *
      rw [mul_pow] at y1 ⊢
      field_simp
      ring

/-- `rubi07_03_02Rule004PowerOfLinearInArccothOverXReduction` over ℝ, with `ln|x|` for the factor whose derivative is `1/x`. -/
def rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionRealForm : CalculusRule := {rubi07_03_02Rule004PowerOfLinearInArccothOverXReduction with
  id := rubi07_03_02Rule004PowerOfLinearInArccothOverXReduction.id ++ "RealForm"
  result := .app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.var "x")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))]
  conditions := []
  offCutComplex := []}

/-- The heads `rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionRealForm` uses. -/
noncomputable def rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionRealForm.heads : List HeadSemantics := []

theorem rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionRealForm.heads rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionRealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env _ t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionRealForm, rubi07_03_02Rule004PowerOfLinearInArccothOverXReduction] at ht ⊢
    read_rule at ht ⊢
    obtain ⟨⟨⟨u0, hT⟩, hw⟩, x0⟩ := ht
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have y1 : ¬1 + -1 * (env "c" * t) ^ 2 = 0 := one_sub_sq_ne_zero_of_arctanh_inv_defined ic hT u0
    have hl : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) := (ln_defined_abs_real E t).2 x0
    have ha : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs t := abs_defined_real E t
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by field_simp; linear_combination -h)
    obtain ⟨w1, e1⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := ((hasDerivAt_arccoth_comp ic dl u0 hT).const_mul (env "b")).const_add (env "a")
    have hB := ((L.pow.deriv _ _ hw).comp t dA).fun_mul ((IsLogarithmOn.real_ln_abs E).deriv t x0)
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
    rotate_right
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExtension.realWithHeads E).pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N at *
      generalize env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹ = W at *
      rw [mul_pow] at y1 ⊢
      field_simp
      ring
    all_goals
      repeat' first | assumption | apply And.intro⟩

theorem rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01.heads rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01.heads])
    (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01] at hc ht
      read_rule at hc ht ⊢
      have c0 : ¬env "c" = 0 := left_ne_zero_of_mul ht.1.1.1
      have h1 := (hasDerivAt_id' t).const_mul (env "c")
      exact ⟨_, h1, by simpa using c0⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    obtain ⟨⟨⟨u0, hT⟩, hw⟩, x0⟩ := ht
    have hI : HasDerivAt (fun v => -1 * env "c" * v) (-1 * env "c") t := by simpa using (hasDerivAt_id' t).const_mul (-1 * env "c")
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have y1 : ¬1 + -1 * (env "c" * t) ^ 2 = 0 := one_sub_sq_ne_zero_of_arctanh_inv_defined ic hT u0
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
    have g5 : 1 + -1 * env "c" * t ≠ 0 := fun h => z0 (by field_simp; linear_combination (-1 - env "c" * t) * h)
    have g4 : -1 * env "c" * t ≠ 1 := fun h => z0 (by field_simp; linear_combination (1 - env "c" * t) * h)
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by field_simp; linear_combination -h)
    obtain ⟨k1, k2, k3⟩ := arccoth_moebius E hI (by convert hcut using 1; ring) g5 g4
    have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
    obtain ⟨w1, e1⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := ((hasDerivAt_arccoth_comp ic dl u0 hT).const_mul (env "b")).const_add (env "a")
    have hB := (((L.pow.deriv _ _ hw).comp t dA).const_mul 2).fun_mul k3
    simp only [m2]
    refine ⟨_, fun _ => -2 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
      ring
    · repeat' first | assumption | apply And.intro
    · repeat' first | assumption | apply And.intro
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExtension.complexWithHeads E).pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N at *
      generalize env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹ = W at *
      rw [mul_pow] at y1 ⊢
      field_simp
      ring

/-- `rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01` over ℝ, with `ln|x|` for the factor whose derivative is `1/x`. -/
def rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01RealForm : CalculusRule := {rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01 with
  id := rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01.id ++ "RealForm"
  result := .app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.var "x")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))]
  conditions := []
  offCutComplex := []}

/-- The heads `rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01RealForm` uses. -/
noncomputable def rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01RealForm.heads : List HeadSemantics := []

theorem rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01RealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01RealForm.heads rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01RealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01RealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env _ t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01RealForm, rubi07_03_02Rule004PowerOfLinearInArccothOverXReductionCopyFrom07_03_01] at ht ⊢
    read_rule at ht ⊢
    obtain ⟨⟨⟨u0, hT⟩, hw⟩, x0⟩ := ht
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have y1 : ¬1 + -1 * (env "c" * t) ^ 2 = 0 := one_sub_sq_ne_zero_of_arctanh_inv_defined ic hT u0
    have hl : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) := (ln_defined_abs_real E t).2 x0
    have ha : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs t := abs_defined_real E t
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by field_simp; linear_combination -h)
    obtain ⟨w1, e1⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := ((hasDerivAt_arccoth_comp ic dl u0 hT).const_mul (env "b")).const_add (env "a")
    have hB := ((L.pow.deriv _ _ hw).comp t dA).fun_mul ((IsLogarithmOn.real_ln_abs E).deriv t x0)
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
    rotate_right
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExtension.realWithHeads E).pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N at *
      generalize env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹ = W at *
      rw [mul_pow] at y1 ⊢
      field_simp
      ring
    all_goals
      repeat' first | assumption | apply And.intro⟩

end OSR.Rubi
