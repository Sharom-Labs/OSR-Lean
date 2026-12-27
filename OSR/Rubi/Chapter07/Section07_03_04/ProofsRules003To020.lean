module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules001To012WithPowersOfLinearInArccothOrArctanh
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules019To136
public import OSR.Toolkit.CutResultLaws
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanLogarithm
import OSR.Toolkit.ArctanhParts
import OSR.Toolkit.CutResultSeveral
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmSlopes
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section .3.4: integration by parts with a logarithm in the result, over ℝ and over ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cuts of the logarithms in the result. -/
theorem rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01.heads rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01.heads])
    (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01] at hc ht
      read_rule at hc ht ⊢
      obtain ⟨d0, e0⟩ := hc
      have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
      obtain ⟨m1, m2⟩ := (hasLogarithmicDerivativeAt_two_sub_two_div d0 e0 (left_ne_zero_of_mul v0) (right_ne_zero_of_mul v0)).hasDerivAt_and_ne_zero (mul_ne_zero d0 (inv_ne_zero v0))
      have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 (right_ne_zero_of_mul v0)).1
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    obtain ⟨d0, e0⟩ := hc
    have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
    have t0 := left_ne_zero_of_mul v0
    have u0 := right_ne_zero_of_mul v0
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
    have sl := hasLogarithmicDerivativeAt_two_sub_two_div d0 e0 t0 u0
    have dl := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt sl hcut
    have hl : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := ln_defined_of_mem_slitPlane E hcut
    have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
    refine ⟨_, fun s => if s = "I1" then -1 * env "b" * env "c" * env "p" * (env "d")⁻¹ else 0, _, fun v z => by simp only [ite_true, String.reduceEq, ite_false]; ring,
      (w4.fun_mul dl).mul_const (env "d")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") = N
      generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
      field_simp
      ring

/-- `rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01` with `ln|u|` for `ln(u)`, for ℝ. -/
def rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01RealForm : CalculusRule := {rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01 with
  id := rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01.id ++ "RealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01RealForm` uses. -/
def rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01RealForm.heads : List HeadSemantics := []

theorem rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01RealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01RealForm.heads rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01RealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01RealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01RealForm, rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionCopyFrom07_03_01] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    obtain ⟨d0, e0⟩ := hc
    have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
    have t0 := left_ne_zero_of_mul v0
    have u0 := right_ne_zero_of_mul v0
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
    have sl := hasLogarithmicDerivativeAt_two_sub_two_div d0 e0 t0 u0
    have dl := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt sl sl.1
    have hl : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹)) := (ln_defined_abs_real E _).2 sl.1
    have hla : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := abs_defined_real E _
    have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p" * (env "d")⁻¹, _, fun v z => by ring,
      (w4.fun_mul dl).mul_const (env "d")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") = N
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReduction.heads rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReduction.heads])
    (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReduction] at hc ht
      read_rule at hc ht ⊢
      obtain ⟨d0, e0⟩ := hc
      have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
      obtain ⟨m1, m2⟩ := (hasLogarithmicDerivativeAt_two_sub_two_div d0 e0 (left_ne_zero_of_mul v0) (right_ne_zero_of_mul v0)).hasDerivAt_and_ne_zero (mul_ne_zero d0 (inv_ne_zero v0))
      have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 (right_ne_zero_of_mul v0)).1
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    obtain ⟨d0, e0⟩ := hc
    have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
    have t0 := left_ne_zero_of_mul v0
    have u0 := right_ne_zero_of_mul v0
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
    have sl := hasLogarithmicDerivativeAt_two_sub_two_div d0 e0 t0 u0
    have dl := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt sl hcut
    have hl : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := ln_defined_of_mem_slitPlane E hcut
    have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
    refine ⟨_, fun s => if s = "I1" then -1 * env "b" * env "c" * env "p" * (env "d")⁻¹ else 0, _, fun v z => by simp only [ite_true, String.reduceEq, ite_false]; ring,
      (w4.fun_mul dl).mul_const (env "d")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") = N
      generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
      field_simp
      ring

/-- `rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReduction` with `ln|u|` for `ln(u)`, for ℝ. -/
def rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionRealForm : CalculusRule := {rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReduction with
  id := rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReduction.id ++ "RealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionRealForm` uses. -/
def rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionRealForm.heads : List HeadSemantics := []

theorem rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionRealForm.heads rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionRealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReductionRealForm, rubi07_03_04Rule003PowerOfLinearInArctanhOverProductOfXAndLinearReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    obtain ⟨d0, e0⟩ := hc
    have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
    have t0 := left_ne_zero_of_mul v0
    have u0 := right_ne_zero_of_mul v0
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
    have sl := hasLogarithmicDerivativeAt_two_sub_two_div d0 e0 t0 u0
    have dl := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt sl sl.1
    have hl : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹)) := (ln_defined_abs_real E _).2 sl.1
    have hla : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := abs_defined_real E _
    have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p" * (env "d")⁻¹, _, fun v z => by ring,
      (w4.fun_mul dl).mul_const (env "d")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") = N
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReduction.heads rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReduction.heads])
    (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReduction] at hc ht
      read_rule at hc ht ⊢
      obtain ⟨d0, e0⟩ := hc
      have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
      obtain ⟨m1, m2⟩ := (hasLogarithmicDerivativeAt_two_sub_two_div d0 e0 (left_ne_zero_of_mul v0) (right_ne_zero_of_mul v0)).hasDerivAt_and_ne_zero (mul_ne_zero d0 (inv_ne_zero v0))
      have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 (right_ne_zero_of_mul v0)).1
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    obtain ⟨d0, e0⟩ := hc
    have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
    have t0 := left_ne_zero_of_mul v0
    have u0 := right_ne_zero_of_mul v0
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
    have sl := hasLogarithmicDerivativeAt_two_sub_two_div d0 e0 t0 u0
    have dl := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt sl hcut
    have hl : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := ln_defined_of_mem_slitPlane E hcut
    have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
    refine ⟨_, fun s => if s = "I1" then -1 * env "b" * env "c" * env "p" * (env "d")⁻¹ else 0, _, fun v z => by simp only [ite_true, String.reduceEq, ite_false]; ring,
      (w4.fun_mul dl).mul_const (env "d")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N
      generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p" + -1 * 1) = M
      field_simp
      ring

/-- `rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReduction` with `ln|u|` for `ln(u)`, for ℝ. -/
def rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReductionRealForm : CalculusRule := {rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReduction with
  id := rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReduction.id ++ "RealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReductionRealForm` uses. -/
def rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReductionRealForm.heads : List HeadSemantics := []

theorem rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReductionRealForm.heads rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReductionRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReductionRealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReductionRealForm, rubi07_03_04Rule004PowerOfLinearInArccothOverProductOfXAndLinearReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    obtain ⟨d0, e0⟩ := hc
    have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
    have t0 := left_ne_zero_of_mul v0
    have u0 := right_ne_zero_of_mul v0
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
    have sl := hasLogarithmicDerivativeAt_two_sub_two_div d0 e0 t0 u0
    have dl := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt sl sl.1
    have hl : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹)) := (ln_defined_abs_real E _).2 sl.1
    have hla : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := abs_defined_real E _
    have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p" * (env "d")⁻¹, _, fun v z => by ring,
      (w4.fun_mul dl).mul_const (env "d")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The derivative of `ln(k (a + b W))/(b c d)`, where `W' = c/(1 - c² x²)`. -/
theorem Section07_03_04.hasDerivAt_log_linear_in_arctanh {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : IsLogarithmOn g S) {W : 𝕜 → 𝕜} {k a b c d e t : 𝕜}
    (he : e = -(c ^ 2 * d)) (b0 : ¬b = 0) (c0 : ¬c = 0) (u0 : ¬1 + -1 * c ^ 2 * t ^ 2 = 0) (d0 : ¬d = 0)
    (hW : HasDerivAt W (c * (1 + -1 * c ^ 2 * t ^ 2)⁻¹) t) (hS : S (k * (a + b * W t))) :
    HasDerivAt (fun v => g (k * (a + b * W v)) * (b * c * d)⁻¹) ((d + e * t ^ 2) * (a + b * W t))⁻¹ t := by
  have h0 := G.ne _ hS
  have k0 := left_ne_zero_of_mul h0
  have y0 := right_ne_zero_of_mul h0
  have h1 := G.comp (((hW.const_mul b).const_add a).const_mul k) hS
  refine (h1.mul_const _).congr_deriv ?_
  rw [he, show d + -(c ^ 2 * d) * t ^ 2 = d * (1 + -1 * c ^ 2 * t ^ 2) by ring]
  generalize a + b * W t = y at *
  generalize 1 + -1 * c ^ 2 * t ^ 2 = u at *
  field_simp

theorem Section07_03_04.ne_zero_of_quadratic_mul_ne_zero {c d e t y : 𝕜} (he : e = -(c ^ 2 * d)) (h : ¬(d + e * t ^ 2) * y = 0) : ¬d = 0 ∧ ¬y = 0 :=
  ⟨fun h0 => left_ne_zero_of_mul h (by rw [he, h0]; ring), right_ne_zero_of_mul h⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedForm.heads rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedForm.heads]) (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedForm] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨kd, k0⟩, he', b0, c0⟩ := hc
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
    obtain ⟨h1, h2⟩ := ht
    obtain ⟨u0, hW⟩ := hasDerivAt_arctanh_scale ic h1
    exact ⟨_, ⟨kd, h1⟩, ((hW.const_mul (env "b")).const_add (env "a")).const_mul _,
      mul_ne_zero k0 (mul_ne_zero b0 (mul_ne_zero c0 (inv_ne_zero u0)))⟩) fun E _ env hc t hF => by
    have ic := inverseFunctionDerivativeLaws_complexAwayFromLogCut E
    simp only [rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedForm, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨⟨kd, k0⟩, he', b0, c0⟩ := hc
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
    have near := hF.mono fun v hv => (⟨hv.1.1, Section07_03_04.ne_zero_of_quadratic_mul_ne_zero he hv.1.2, hv.2⟩ : _ ∧ _ ∧ _)
    obtain ⟨h1, ⟨d0, y0⟩, hS⟩ := near.self_of_nhds
    obtain ⟨u0, hW⟩ := hasDerivAt_arctanh_scale ic h1
    refine ⟨_, _, Section07_03_04.hasDerivAt_log_linear_in_arctanh (IsLogarithmOn.complex_away_from_log_cut E) he b0 c0 u0 d0 hW hS, by ring, near.mono fun v hv => ?_⟩
    have h3 := mul_ne_zero (mul_ne_zero b0 c0) d0
    have h4 : (complexAwayFromLogCut E).lnDefined _ := hv.2.2
    have h6 := hv.1
    tauto

/-- `rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedForm` with `ln|u|` for `ln(u)`, for ℝ. -/
def rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedFormRealForm : CalculusRule := {rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedForm with
  id := rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedForm.id ++ "RealForm"
  result := (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.int (-1))))
  offCutComplex := []}

/-- The heads `rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedFormRealForm` uses. -/
def rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedFormRealForm.heads : List HeadSemantics := []

theorem rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedFormRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedFormRealForm.heads rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedFormRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedFormRealForm.heads], fun E _ => by
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
    simp only [rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedFormRealForm, rubi07_03_04Rule019OneOverProductOfQuadraticBinomialAndLinearInArctanhClosedForm] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨⟨kd, k0⟩, he', b0, c0⟩ := hc
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
    have near := hF.mono fun v hv => (⟨hv.1, Section07_03_04.ne_zero_of_quadratic_mul_ne_zero he hv.2⟩ : _ ∧ _)
    obtain ⟨h1, d0, y0⟩ := near.self_of_nhds
    obtain ⟨u0, hW⟩ := hasDerivAt_arctanh_scale ic h1
    refine ⟨_, _, Section07_03_04.hasDerivAt_log_linear_in_arctanh (IsLogarithmOn.real_ln_abs E) he b0 c0 u0 d0 hW (mul_ne_zero k0 y0), by ring, near.mono fun v hv => ?_⟩
    have h3 := mul_ne_zero (mul_ne_zero b0 c0) d0
    have h4 := (ln_defined_abs_real E _).2 (mul_ne_zero k0 hv.2.2)
    have h6 := hv.1
    simp only [abs_defined_real, and_true]
    tauto⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedForm.heads rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedForm.heads]) (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedForm] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨kd, k0⟩, he', b0⟩ := hc
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
    obtain ⟨h1, h2⟩ := ht
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul h1.1
    obtain ⟨u0, hW⟩ := hasDerivAt_arccoth_scale ic h1.1 h1.2
    exact ⟨_, ⟨kd, h1⟩, ((hW.const_mul (env "b")).const_add (env "a")).const_mul _,
      mul_ne_zero k0 (mul_ne_zero b0 (mul_ne_zero c0 (inv_ne_zero u0)))⟩) fun E _ env hc t hF => by
    have ic := inverseFunctionDerivativeLaws_complexAwayFromLogCut E
    simp only [rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedForm, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨⟨kd, k0⟩, he', b0⟩ := hc
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
    have near := hF.mono fun v hv => (⟨hv.1.1, Section07_03_04.ne_zero_of_quadratic_mul_ne_zero he hv.1.2, hv.2⟩ : _ ∧ _ ∧ _)
    obtain ⟨h1, ⟨d0, y0⟩, hS⟩ := near.self_of_nhds
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul h1.1
    obtain ⟨u0, hW⟩ := hasDerivAt_arccoth_scale ic h1.1 h1.2
    refine ⟨_, _, Section07_03_04.hasDerivAt_log_linear_in_arctanh (IsLogarithmOn.complex_away_from_log_cut E) he b0 c0 u0 d0 hW hS, by ring, near.mono fun v hv => ?_⟩
    have h3 := mul_ne_zero (mul_ne_zero b0 c0) d0
    have h4 : (complexAwayFromLogCut E).lnDefined _ := hv.2.2
    have h6 := hv.1
    tauto

/-- `rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedForm` with `ln|u|` for `ln(u)`, for ℝ. -/
def rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedFormRealForm : CalculusRule := {rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedForm with
  id := rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedForm.id ++ "RealForm"
  result := (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.int (-1))))
  offCutComplex := []}

/-- The heads `rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedFormRealForm` uses. -/
def rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedFormRealForm.heads : List HeadSemantics := []

theorem rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedFormRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedFormRealForm.heads rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedFormRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedFormRealForm.heads], fun E _ => by
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
    simp only [rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedFormRealForm, rubi07_03_04Rule020OneOverProductOfQuadraticBinomialAndLinearInArccothClosedForm] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨⟨kd, k0⟩, he', b0⟩ := hc
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
    have near := hF.mono fun v hv => (⟨hv.1, Section07_03_04.ne_zero_of_quadratic_mul_ne_zero he hv.2⟩ : _ ∧ _)
    obtain ⟨h1, d0, y0⟩ := near.self_of_nhds
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul h1.1
    obtain ⟨u0, hW⟩ := hasDerivAt_arccoth_scale ic h1.1 h1.2
    refine ⟨_, _, Section07_03_04.hasDerivAt_log_linear_in_arctanh (IsLogarithmOn.real_ln_abs E) he b0 c0 u0 d0 hW (mul_ne_zero k0 y0), by ring, near.mono fun v hv => ?_⟩
    have h3 := mul_ne_zero (mul_ne_zero b0 c0) d0
    have h4 := (ln_defined_abs_real E _).2 (mul_ne_zero k0 hv.2.2)
    have h6 := hv.1
    simp only [abs_defined_real, and_true]
    tauto⟩

end OSR.Rubi
