module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_03.StatedRules001To022
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanLogarithm
import OSR.Toolkit.ArctanPowers
import OSR.Toolkit.ArctanhOfFunction
import OSR.Toolkit.CutResultSeveral
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmSlopes
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section .3.3: `arctanh(c xⁿ)` and `arccoth(c xⁿ)` over `d + e x`, over ℝ and over ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cuts of the logarithms in the result. -/
theorem rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction.heads rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction] at hc ht
      read_rule at hc ht ⊢
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      obtain ⟨m1, m2⟩ := (hasLogarithmicDerivativeAt_linear u0).hasDerivAt_and_ne_zero (mul_ne_zero hc (inv_ne_zero u0))
      exact ⟨_, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : P.powDefined t (env "n") := by tauto
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * P.pow t (env "n")) := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne_zero_of_arctanh_defined ic hT
    have t1 := ((hasDerivAt_arctanh_comp ic dx hT).const_mul (env "b")).const_add (env "a")
    have dl := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt (hasLogarithmicDerivativeAt_linear u0) hcut
    have hl : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (env "d" + env "e" * t) := ln_defined_of_mem_slitPlane E hcut
    have y1 : P.powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : P.pow t (env "n" + -1 * 1) = P.pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * P.pow t (env "n") ^ 2 = 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * P.pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun s => if s = "I1" then -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹) else 0, _, fun v z => by simp only [ite_true, String.reduceEq, ite_false]; ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      rw [x2, y2, g5]
      generalize 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 = Z at *
      generalize P.pow t (env "n") = N at *
      field_simp
      ring

/-- `rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction` with `ln|u|` for `ln(u)`, for ℝ. -/
def rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionRealForm : CalculusRule := {rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction with
  id := rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction.id ++ "RealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.var "e") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (2)))) (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionRealForm` uses. -/
def rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionRealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionRealForm.heads rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionRealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionRealForm, rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : P.powDefined t (env "n") := by tauto
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * P.pow t (env "n")) := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne_zero_of_arctanh_defined ic hT
    have t1 := ((hasDerivAt_arctanh_comp ic dx hT).const_mul (env "b")).const_add (env "a")
    have dl := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt (hasLogarithmicDerivativeAt_linear u0) u0
    have hl : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (env "d" + env "e" * t)) := (ln_defined_abs_real E _).2 u0
    have hla : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (env "d" + env "e" * t) := abs_defined_real E _
    have y1 : P.powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : P.pow t (env "n" + -1 * 1) = P.pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * P.pow t (env "n") ^ 2 = 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * P.pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun _ => -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹), _, fun v z => by ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    rw [x2, y2, g5]
    generalize 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 = Z at *
    generalize P.pow t (env "n") = N at *
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopy.heads rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopy.heads])
    (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopy] at hc ht
      read_rule at hc ht ⊢
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      obtain ⟨m1, m2⟩ := (hasLogarithmicDerivativeAt_linear u0).hasDerivAt_and_ne_zero (mul_ne_zero hc (inv_ne_zero u0))
      exact ⟨_, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopy, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopy, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : P.powDefined t (env "n") := by tauto
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * P.pow t (env "n")) := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne_zero_of_arctanh_defined ic hT
    have t1 := ((hasDerivAt_arctanh_comp ic dx hT).const_mul (env "b")).const_add (env "a")
    have dl := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt (hasLogarithmicDerivativeAt_linear u0) hcut
    have hl : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (env "d" + env "e" * t) := ln_defined_of_mem_slitPlane E hcut
    have y1 : P.powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : P.pow t (env "n" + -1 * 1) = P.pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * P.pow t (env "n") ^ 2 = 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * P.pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun s => if s = "I1" then -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹) else 0, _, fun v z => by simp only [ite_true, String.reduceEq, ite_false]; ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      rw [x2, y2, g5]
      generalize 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 = Z at *
      generalize P.pow t (env "n") = N at *
      field_simp
      ring

/-- `rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopy` with `ln|u|` for `ln(u)`, for ℝ. -/
def rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopyRealForm : CalculusRule := {rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopy with
  id := rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopy.id ++ "RealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopyRealForm` uses. -/
def rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopyRealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopyRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopyRealForm.heads rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopyRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopyRealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopyRealForm, rubi07_03_03Rule013LinearInArctanhOfXPowerOverLinearReductionListCopy] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : P.powDefined t (env "n") := by tauto
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * P.pow t (env "n")) := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne_zero_of_arctanh_defined ic hT
    have t1 := ((hasDerivAt_arctanh_comp ic dx hT).const_mul (env "b")).const_add (env "a")
    have dl := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt (hasLogarithmicDerivativeAt_linear u0) u0
    have hl : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (env "d" + env "e" * t)) := (ln_defined_abs_real E _).2 u0
    have hla : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (env "d" + env "e" * t) := abs_defined_real E _
    have y1 : P.powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : P.pow t (env "n" + -1 * 1) = P.pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * P.pow t (env "n") ^ 2 = 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * P.pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun _ => -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹), _, fun v z => by ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    rw [x2, y2, g5]
    generalize 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 = Z at *
    generalize P.pow t (env "n") = N at *
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction.heads rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction] at hc ht
      read_rule at hc ht ⊢
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      obtain ⟨m1, m2⟩ := (hasLogarithmicDerivativeAt_linear u0).hasDerivAt_and_ne_zero (mul_ne_zero hc (inv_ne_zero u0))
      exact ⟨_, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : P.powDefined t (env "n") := by tauto
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * P.pow t (env "n"))⁻¹ := by tauto
    have q0 : ¬(env "c" * P.pow t (env "n")) = 0 := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne_zero_of_arctanh_inv_defined ic hT q0
    have t1 := ((hasDerivAt_arccoth_comp ic dx q0 hT).const_mul (env "b")).const_add (env "a")
    have dl := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt (hasLogarithmicDerivativeAt_linear u0) hcut
    have hl : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (env "d" + env "e" * t) := ln_defined_of_mem_slitPlane E hcut
    have y1 : P.powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : P.pow t (env "n" + -1 * 1) = P.pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * P.pow t (env "n") ^ 2 = 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * P.pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun s => if s = "I1" then -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹) else 0, _, fun v z => by simp only [ite_true, String.reduceEq, ite_false]; ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      rw [x2, y2, g5]
      generalize 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 = Z at *
      generalize P.pow t (env "n") = N at *
      field_simp
      ring

/-- `rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction` with `ln|u|` for `ln(u)`, for ℝ. -/
def rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionRealForm : CalculusRule := {rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction with
  id := rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction.id ++ "RealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.var "e") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (2)))) (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionRealForm` uses. -/
def rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionRealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionRealForm.heads rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionRealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionRealForm, rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : P.powDefined t (env "n") := by tauto
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * P.pow t (env "n"))⁻¹ := by tauto
    have q0 : ¬(env "c" * P.pow t (env "n")) = 0 := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne_zero_of_arctanh_inv_defined ic hT q0
    have t1 := ((hasDerivAt_arccoth_comp ic dx q0 hT).const_mul (env "b")).const_add (env "a")
    have dl := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt (hasLogarithmicDerivativeAt_linear u0) u0
    have hl : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (env "d" + env "e" * t)) := (ln_defined_abs_real E _).2 u0
    have hla : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (env "d" + env "e" * t) := abs_defined_real E _
    have y1 : P.powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : P.pow t (env "n" + -1 * 1) = P.pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * P.pow t (env "n") ^ 2 = 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * P.pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun _ => -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹), _, fun v z => by ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    rw [x2, y2, g5]
    generalize 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 = Z at *
    generalize P.pow t (env "n") = N at *
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopy.heads rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopy.heads])
    (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopy] at hc ht
      read_rule at hc ht ⊢
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      obtain ⟨m1, m2⟩ := (hasLogarithmicDerivativeAt_linear u0).hasDerivAt_and_ne_zero (mul_ne_zero hc (inv_ne_zero u0))
      exact ⟨_, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopy, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopy, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : P.powDefined t (env "n") := by tauto
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * P.pow t (env "n"))⁻¹ := by tauto
    have q0 : ¬(env "c" * P.pow t (env "n")) = 0 := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne_zero_of_arctanh_inv_defined ic hT q0
    have t1 := ((hasDerivAt_arccoth_comp ic dx q0 hT).const_mul (env "b")).const_add (env "a")
    have dl := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt (hasLogarithmicDerivativeAt_linear u0) hcut
    have hl : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (env "d" + env "e" * t) := ln_defined_of_mem_slitPlane E hcut
    have y1 : P.powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : P.pow t (env "n" + -1 * 1) = P.pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * P.pow t (env "n") ^ 2 = 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * P.pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun s => if s = "I1" then -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹) else 0, _, fun v z => by simp only [ite_true, String.reduceEq, ite_false]; ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      rw [x2, y2, g5]
      generalize 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 = Z at *
      generalize P.pow t (env "n") = N at *
      field_simp
      ring

/-- `rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopy` with `ln|u|` for `ln(u)`, for ℝ. -/
def rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopyRealForm : CalculusRule := {rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopy with
  id := rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopy.id ++ "RealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopyRealForm` uses. -/
def rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopyRealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopyRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopyRealForm.heads rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopyRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopyRealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopyRealForm, rubi07_03_03Rule014LinearInArccothOfXPowerOverLinearReductionListCopy] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : P.powDefined t (env "n") := by tauto
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * P.pow t (env "n"))⁻¹ := by tauto
    have q0 : ¬(env "c" * P.pow t (env "n")) = 0 := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne_zero_of_arctanh_inv_defined ic hT q0
    have t1 := ((hasDerivAt_arccoth_comp ic dx q0 hT).const_mul (env "b")).const_add (env "a")
    have dl := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt (hasLogarithmicDerivativeAt_linear u0) u0
    have hl : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (env "d" + env "e" * t)) := (ln_defined_abs_real E _).2 u0
    have hla : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (env "d" + env "e" * t) := abs_defined_real E _
    have y1 : P.powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : P.pow t (env "n" + -1 * 1) = P.pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * P.pow t (env "n") ^ 2 = 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * P.pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun _ => -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹), _, fun v z => by ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    rw [x2, y2, g5]
    generalize 1 + -1 * (env "c" * P.pow t (env "n")) ^ 2 = Z at *
    generalize P.pow t (env "n") = N at *
    field_simp
    ring⟩

end OSR.Rubi
