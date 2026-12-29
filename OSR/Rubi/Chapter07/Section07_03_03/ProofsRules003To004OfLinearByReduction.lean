module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_03.StatedRules001To022
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanLogarithm
import OSR.Toolkit.ArctanhParts
import OSR.Toolkit.CutResultSeveral
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmSlopes
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section .3.3: two logarithms in the result, over ℝ and over ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cuts of the logarithms in the result. -/
theorem rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01.heads rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01.heads])
    (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨k0, c0, e0⟩ := hc
      have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      have g1 : ¬1 + env "c" * t = 0 := (fun h => (hasDerivAt_arctanh_scale (InverseFunctionDerivativeLaws.complex_with_heads E) (c := env "c") (t := t) (by tauto)).1 (by linear_combination (1 - env "c" * t) * h))
      have s2 := hasLogarithmicDerivativeAt_moebius c0 k1 g1 u0
      have z := moebius_logDeriv_ne_zero (c := env "c") (d := env "d") (e := env "e") (t := t) (fun h => k0 (by linear_combination (env "c" * env "d" + env "e") * h)) g1 u0
      have m0 := mul_ne_zero k1 g1
      obtain ⟨m1, m2⟩ := (s2).hasDerivAt_and_ne_zero z
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := hasLogarithmicDerivativeAt_two_div_one_add_mul g1
    have s2 := hasLogarithmicDerivativeAt_moebius c0 k1 g1 u0
    have l1 := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s1 (two_mul_inv_mem_slitPlane hT.1)
    have l2 := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s2 hcut
    have h1 : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 * (1 + env "c" * t)⁻¹) := ln_defined_of_mem_slitPlane E (two_mul_inv_mem_slitPlane hT.1)
    have h2 : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := ln_defined_of_mem_slitPlane E hcut
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun s => if s = "I1" then env "b" * env "c" * (env "e")⁻¹ else -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z => by simp only [ite_true, String.reduceEq, ite_false]; ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      generalize (FieldInterpretation.complex.withHeadInterpretation E).ln (2 * (1 + env "c" * t)⁻¹) = A
      generalize (FieldInterpretation.complex.withHeadInterpretation E).ln (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) = B
      have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
      rw [g5] at g4 ⊢
      have g6 := right_ne_zero_of_mul g4
      field_simp
      ring

/-- `rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01` with `ln|u|` for `ln(u)`, for ℝ. -/
def rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01RealForm : CalculusRule := {rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01 with
  id := rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01.id ++ "RealForm"
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01RealForm` uses. -/
def rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01RealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01RealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01RealForm.heads rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01RealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01RealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01RealForm, rubi07_03_03Rule003LinearInArctanhOverLinearReductionCopyFrom07_03_01] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := hasLogarithmicDerivativeAt_two_div_one_add_mul g1
    have s2 := hasLogarithmicDerivativeAt_moebius c0 k1 g1 u0
    have l1 := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s1 s1.1
    have l2 := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s2 s2.1
    have h1 : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * (1 + env "c" * t)⁻¹)) := (ln_defined_abs_real E _).2 s1.1
    have h1a : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (2 * (1 + env "c" * t)⁻¹) := abs_defined_real E _
    have h2 : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) := (ln_defined_abs_real E _).2 s2.1
    have h2a : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := abs_defined_real E _
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun _ => env "b" * env "c" * (env "e")⁻¹, fun _ => -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z₁ z₂ => by ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, by tauto, ?_⟩
    beta_reduce
    generalize (FieldInterpretation.real.withHeadInterpretation E).ln ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * (1 + env "c" * t)⁻¹)) = A
    generalize (FieldInterpretation.real.withHeadInterpretation E).ln ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) = B
    have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
    rw [g5] at g4 ⊢
    have g6 := right_ne_zero_of_mul g4
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rubi07_03_03Rule003LinearInArctanhOverLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule003LinearInArctanhOverLinearReduction.heads rubi07_03_03Rule003LinearInArctanhOverLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_03Rule003LinearInArctanhOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_03Rule003LinearInArctanhOverLinearReduction] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨k0, c0, e0⟩ := hc
      have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      have g1 : ¬1 + env "c" * t = 0 := (fun h => (hasDerivAt_arctanh_scale (InverseFunctionDerivativeLaws.complex_with_heads E) (c := env "c") (t := t) (by tauto)).1 (by linear_combination (1 - env "c" * t) * h))
      have s2 := hasLogarithmicDerivativeAt_moebius c0 k1 g1 u0
      have z := moebius_logDeriv_ne_zero (c := env "c") (d := env "d") (e := env "e") (t := t) (fun h => k0 (by linear_combination (env "c" * env "d" + env "e") * h)) g1 u0
      have m0 := mul_ne_zero k1 g1
      obtain ⟨m1, m2⟩ := (s2).hasDerivAt_and_ne_zero z
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_03Rule003LinearInArctanhOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_03Rule003LinearInArctanhOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := hasLogarithmicDerivativeAt_two_div_one_add_mul g1
    have s2 := hasLogarithmicDerivativeAt_moebius c0 k1 g1 u0
    have l1 := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s1 (two_mul_inv_mem_slitPlane hT.1)
    have l2 := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s2 hcut
    have h1 : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 * (1 + env "c" * t)⁻¹) := ln_defined_of_mem_slitPlane E (two_mul_inv_mem_slitPlane hT.1)
    have h2 : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := ln_defined_of_mem_slitPlane E hcut
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun s => if s = "I1" then env "b" * env "c" * (env "e")⁻¹ else -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z => by simp only [ite_true, String.reduceEq, ite_false]; ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      generalize (FieldInterpretation.complex.withHeadInterpretation E).ln (2 * (1 + env "c" * t)⁻¹) = A
      generalize (FieldInterpretation.complex.withHeadInterpretation E).ln (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) = B
      have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
      rw [g5] at g4 ⊢
      have g6 := right_ne_zero_of_mul g4
      field_simp
      ring

/-- `rubi07_03_03Rule003LinearInArctanhOverLinearReduction` with `ln|u|` for `ln(u)`, for ℝ. -/
def rubi07_03_03Rule003LinearInArctanhOverLinearReductionRealForm : CalculusRule := {rubi07_03_03Rule003LinearInArctanhOverLinearReduction with
  id := rubi07_03_03Rule003LinearInArctanhOverLinearReduction.id ++ "RealForm"
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_03Rule003LinearInArctanhOverLinearReductionRealForm` uses. -/
def rubi07_03_03Rule003LinearInArctanhOverLinearReductionRealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Rule003LinearInArctanhOverLinearReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule003LinearInArctanhOverLinearReductionRealForm.heads rubi07_03_03Rule003LinearInArctanhOverLinearReductionRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule003LinearInArctanhOverLinearReductionRealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule003LinearInArctanhOverLinearReductionRealForm, rubi07_03_03Rule003LinearInArctanhOverLinearReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := hasLogarithmicDerivativeAt_two_div_one_add_mul g1
    have s2 := hasLogarithmicDerivativeAt_moebius c0 k1 g1 u0
    have l1 := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s1 s1.1
    have l2 := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s2 s2.1
    have h1 : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * (1 + env "c" * t)⁻¹)) := (ln_defined_abs_real E _).2 s1.1
    have h1a : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (2 * (1 + env "c" * t)⁻¹) := abs_defined_real E _
    have h2 : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) := (ln_defined_abs_real E _).2 s2.1
    have h2a : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := abs_defined_real E _
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun _ => env "b" * env "c" * (env "e")⁻¹, fun _ => -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z₁ z₂ => by ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, by tauto, ?_⟩
    beta_reduce
    generalize (FieldInterpretation.real.withHeadInterpretation E).ln ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * (1 + env "c" * t)⁻¹)) = A
    generalize (FieldInterpretation.real.withHeadInterpretation E).ln ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) = B
    have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
    rw [g5] at g4 ⊢
    have g6 := right_ne_zero_of_mul g4
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01.heads rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01.heads])
    (fun E _ => branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨k0, c0, e0⟩ := hc
      have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      have g1 : ¬1 + env "c" * t = 0 := (fun h => (hasDerivAt_arccoth_scale (InverseFunctionDerivativeLaws.complex_with_heads E) (by tauto : ¬env "c" * t = 0) (by tauto)).1 (by linear_combination (1 - env "c" * t) * h))
      have s2 := hasLogarithmicDerivativeAt_moebius c0 k1 g1 u0
      have z := moebius_logDeriv_ne_zero (c := env "c") (d := env "d") (e := env "e") (t := t) (fun h => k0 (by linear_combination (env "c" * env "d" + env "e") * h)) g1 u0
      have m0 := mul_ne_zero k1 g1
      obtain ⟨m1, m2⟩ := s2.hasDerivAt_and_ne_zero z
      exact ⟨_, by tauto, m1, m2⟩) fun env hc t hF => by
      simp only [rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF
      read_rule at hc hF ⊢
      refine ⟨fun v => 2 * (1 + env "c" * v)⁻¹ * -(env "c" * (1 + env "c" * v)⁻¹), hF.mono fun t ht => ?_⟩
      have g1 : ¬1 + env "c" * t = 0 := (fun h => (hasDerivAt_arccoth_scale (InverseFunctionDerivativeLaws.complex_with_heads E) (by tauto : ¬env "c" * t = 0) (by tauto)).1 (by linear_combination (1 - env "c" * t) * h))
      obtain ⟨m1, m2⟩ := (hasLogarithmicDerivativeAt_two_div_one_add_mul g1).hasDerivAt_and_ne_zero (neg_ne_zero.2 (mul_ne_zero hc.2.1 (inv_ne_zero g1)))
      exact ⟨by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := hasLogarithmicDerivativeAt_two_div_one_add_mul g1
    have s2 := hasLogarithmicDerivativeAt_moebius c0 k1 g1 u0
    have l1 := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s1 hcut.1
    have l2 := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s2 hcut.2
    have h1 : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 * (1 + env "c" * t)⁻¹) := ln_defined_of_mem_slitPlane E hcut.1
    have h2 : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := ln_defined_of_mem_slitPlane E hcut.2
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun s => if s = "I1" then env "b" * env "c" * (env "e")⁻¹ else -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z => by simp only [ite_true, String.reduceEq, ite_false]; ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      generalize (FieldInterpretation.complex.withHeadInterpretation E).ln (2 * (1 + env "c" * t)⁻¹) = A
      generalize (FieldInterpretation.complex.withHeadInterpretation E).ln (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) = B
      have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
      rw [g5] at g4 ⊢
      have g6 := right_ne_zero_of_mul g4
      field_simp
      ring

/-- `rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01` with `ln|u|` for `ln(u)`, for ℝ. -/
def rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01RealForm : CalculusRule := {rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01 with
  id := rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01.id ++ "RealForm"
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01RealForm` uses. -/
def rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01RealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01RealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01RealForm.heads rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01RealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01RealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01RealForm, rubi07_03_03Rule004LinearInArccothOverLinearReductionCopyFrom07_03_01] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := hasLogarithmicDerivativeAt_two_div_one_add_mul g1
    have s2 := hasLogarithmicDerivativeAt_moebius c0 k1 g1 u0
    have l1 := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s1 s1.1
    have l2 := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s2 s2.1
    have h1 : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * (1 + env "c" * t)⁻¹)) := (ln_defined_abs_real E _).2 s1.1
    have h1a : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (2 * (1 + env "c" * t)⁻¹) := abs_defined_real E _
    have h2 : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) := (ln_defined_abs_real E _).2 s2.1
    have h2a : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := abs_defined_real E _
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun _ => env "b" * env "c" * (env "e")⁻¹, fun _ => -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z₁ z₂ => by ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, by tauto, ?_⟩
    beta_reduce
    generalize (FieldInterpretation.real.withHeadInterpretation E).ln ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * (1 + env "c" * t)⁻¹)) = A
    generalize (FieldInterpretation.real.withHeadInterpretation E).ln ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) = B
    have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
    rw [g5] at g4 ⊢
    have g6 := right_ne_zero_of_mul g4
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rubi07_03_03Rule004LinearInArccothOverLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule004LinearInArccothOverLinearReduction.heads rubi07_03_03Rule004LinearInArccothOverLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_03Rule004LinearInArccothOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_03Rule004LinearInArccothOverLinearReduction] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨k0, c0, e0⟩ := hc
      have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      have g1 : ¬1 + env "c" * t = 0 := (fun h => (hasDerivAt_arccoth_scale (InverseFunctionDerivativeLaws.complex_with_heads E) (by tauto : ¬env "c" * t = 0) (by tauto)).1 (by linear_combination (1 - env "c" * t) * h))
      have s2 := hasLogarithmicDerivativeAt_moebius c0 k1 g1 u0
      have z := moebius_logDeriv_ne_zero (c := env "c") (d := env "d") (e := env "e") (t := t) (fun h => k0 (by linear_combination (env "c" * env "d" + env "e") * h)) g1 u0
      have m0 := mul_ne_zero k1 g1
      obtain ⟨m1, m2⟩ := s2.hasDerivAt_and_ne_zero z
      exact ⟨_, by tauto, m1, m2⟩) fun env hc t hF => by
      simp only [rubi07_03_03Rule004LinearInArccothOverLinearReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF
      read_rule at hc hF ⊢
      refine ⟨fun v => 2 * (1 + env "c" * v)⁻¹ * -(env "c" * (1 + env "c" * v)⁻¹), hF.mono fun t ht => ?_⟩
      have g1 : ¬1 + env "c" * t = 0 := (fun h => (hasDerivAt_arccoth_scale (InverseFunctionDerivativeLaws.complex_with_heads E) (by tauto : ¬env "c" * t = 0) (by tauto)).1 (by linear_combination (1 - env "c" * t) * h))
      obtain ⟨m1, m2⟩ := (hasLogarithmicDerivativeAt_two_div_one_add_mul g1).hasDerivAt_and_ne_zero (neg_ne_zero.2 (mul_ne_zero hc.2.1 (inv_ne_zero g1)))
      exact ⟨by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_03Rule004LinearInArccothOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_03Rule004LinearInArccothOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := hasLogarithmicDerivativeAt_two_div_one_add_mul g1
    have s2 := hasLogarithmicDerivativeAt_moebius c0 k1 g1 u0
    have l1 := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s1 hcut.1
    have l2 := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s2 hcut.2
    have h1 : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 * (1 + env "c" * t)⁻¹) := ln_defined_of_mem_slitPlane E hcut.1
    have h2 : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := ln_defined_of_mem_slitPlane E hcut.2
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun s => if s = "I1" then env "b" * env "c" * (env "e")⁻¹ else -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z => by simp only [ite_true, String.reduceEq, ite_false]; ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      generalize (FieldInterpretation.complex.withHeadInterpretation E).ln (2 * (1 + env "c" * t)⁻¹) = A
      generalize (FieldInterpretation.complex.withHeadInterpretation E).ln (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) = B
      have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
      rw [g5] at g4 ⊢
      have g6 := right_ne_zero_of_mul g4
      field_simp
      ring


/-- Reflect both logarithms when their arguments lie on the opposite chart. -/
def rubi07_03_03Rule004LinearInArccothOverLinearReductionWithReflectedLogarithms : CalculusRule :=
  { rubi07_03_03Rule004LinearInArccothOverLinearReduction with
    id := "integration.rubi07_03_03Rule004LinearInArccothOverLinearReductionWithReflectedLogarithms"
    result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app1 .ln (.app1 .neg (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app1 .neg (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .neg (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
      ("I2", (.app2 .mul (.app1 .ln (.app1 .neg (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
    offCutComplex := [.app1 .neg (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))), .app1 .neg (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))] }

def rubi07_03_03Rule004LinearInArccothOverLinearReductionWithReflectedLogarithms.heads : List HeadSemantics := []

theorem rubi07_03_03Rule004LinearInArccothOverLinearReductionWithReflectedLogarithms_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule004LinearInArccothOverLinearReductionWithReflectedLogarithms.heads rubi07_03_03Rule004LinearInArccothOverLinearReductionWithReflectedLogarithms .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_03Rule004LinearInArccothOverLinearReductionWithReflectedLogarithms.heads])
    (fun E _ => branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_03Rule004LinearInArccothOverLinearReductionWithReflectedLogarithms, rubi07_03_03Rule004LinearInArccothOverLinearReduction] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨k0, c0, e0⟩ := hc
      have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      have g1 : ¬1 + env "c" * t = 0 := (fun h => (hasDerivAt_arccoth_scale (InverseFunctionDerivativeLaws.complex_with_heads E) (by tauto : ¬env "c" * t = 0) (by tauto)).1 (by linear_combination (1 - env "c" * t) * h))
      have s2 := hasLogarithmicDerivativeAt_moebius c0 k1 g1 u0
      have z := moebius_logDeriv_ne_zero (c := env "c") (d := env "d") (e := env "e") (t := t) (fun h => k0 (by linear_combination (env "c" * env "d" + env "e") * h)) g1 u0
      have m0 := mul_ne_zero k1 g1
      obtain ⟨m1, m2⟩ := s2.hasDerivAt_and_ne_zero z
      exact ⟨_, by tauto, m1.fun_neg, neg_ne_zero.mpr m2⟩) fun env hc t hF => by
      simp only [rubi07_03_03Rule004LinearInArccothOverLinearReductionWithReflectedLogarithms, rubi07_03_03Rule004LinearInArccothOverLinearReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF
      read_rule at hc hF ⊢
      refine ⟨fun v => -(2 * (1 + env "c" * v)⁻¹ * -(env "c" * (1 + env "c" * v)⁻¹)), hF.mono fun t ht => ?_⟩
      have g1 : ¬1 + env "c" * t = 0 := (fun h => (hasDerivAt_arccoth_scale (InverseFunctionDerivativeLaws.complex_with_heads E) (by tauto : ¬env "c" * t = 0) (by tauto)).1 (by linear_combination (1 - env "c" * t) * h))
      obtain ⟨m1, m2⟩ := (hasLogarithmicDerivativeAt_two_div_one_add_mul g1).hasDerivAt_and_ne_zero (neg_ne_zero.2 (mul_ne_zero hc.2.1 (inv_ne_zero g1)))
      exact ⟨by tauto, m1.fun_neg, neg_ne_zero.mpr m2⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_03Rule004LinearInArccothOverLinearReductionWithReflectedLogarithms, rubi07_03_03Rule004LinearInArccothOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_03Rule004LinearInArccothOverLinearReductionWithReflectedLogarithms, rubi07_03_03Rule004LinearInArccothOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := hasLogarithmicDerivativeAt_two_div_one_add_mul g1
    have s2 := hasLogarithmicDerivativeAt_moebius c0 k1 g1 u0
    have flipped {f : ℂ → ℂ} {l : ℂ} (hf : HasLogarithmicDerivativeAt f l t) :
        HasLogarithmicDerivativeAt (fun x => -f x) l t :=
      ⟨neg_ne_zero.mpr hf.1, hf.2.fun_neg.congr_deriv (by ring)⟩
    have l1 := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt (flipped s1) hcut.1
    have l2 := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt (flipped s2) hcut.2
    have h1 : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (-(2 * (1 + env "c" * t)⁻¹)) := ln_defined_of_mem_slitPlane E hcut.1
    have h2 : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (-(2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) := ln_defined_of_mem_slitPlane E hcut.2
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun s => if s = "I1" then env "b" * env "c" * (env "e")⁻¹ else -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z => by simp only [ite_true, String.reduceEq, ite_false]; ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      generalize (FieldInterpretation.complex.withHeadInterpretation E).ln (-(2 * (1 + env "c" * t)⁻¹)) = A
      generalize (FieldInterpretation.complex.withHeadInterpretation E).ln (-(2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) = B
      have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
      rw [g5] at g4 ⊢
      have g6 := right_ne_zero_of_mul g4
      field_simp
      ring

/-- `rubi07_03_03Rule004LinearInArccothOverLinearReduction` with `ln|u|` for `ln(u)`, for ℝ. -/
def rubi07_03_03Rule004LinearInArccothOverLinearReductionRealForm : CalculusRule := {rubi07_03_03Rule004LinearInArccothOverLinearReduction with
  id := rubi07_03_03Rule004LinearInArccothOverLinearReduction.id ++ "RealForm"
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_03Rule004LinearInArccothOverLinearReductionRealForm` uses. -/
def rubi07_03_03Rule004LinearInArccothOverLinearReductionRealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Rule004LinearInArccothOverLinearReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule004LinearInArccothOverLinearReductionRealForm.heads rubi07_03_03Rule004LinearInArccothOverLinearReductionRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule004LinearInArccothOverLinearReductionRealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule004LinearInArccothOverLinearReductionRealForm, rubi07_03_03Rule004LinearInArccothOverLinearReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := hasLogarithmicDerivativeAt_two_div_one_add_mul g1
    have s2 := hasLogarithmicDerivativeAt_moebius c0 k1 g1 u0
    have l1 := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s1 s1.1
    have l2 := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt s2 s2.1
    have h1 : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * (1 + env "c" * t)⁻¹)) := (ln_defined_abs_real E _).2 s1.1
    have h1a : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (2 * (1 + env "c" * t)⁻¹) := abs_defined_real E _
    have h2 : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) := (ln_defined_abs_real E _).2 s2.1
    have h2a : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := abs_defined_real E _
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun _ => env "b" * env "c" * (env "e")⁻¹, fun _ => -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z₁ z₂ => by ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, by tauto, ?_⟩
    beta_reduce
    generalize (FieldInterpretation.real.withHeadInterpretation E).ln ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * (1 + env "c" * t)⁻¹)) = A
    generalize (FieldInterpretation.real.withHeadInterpretation E).ln ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) = B
    have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
    rw [g5] at g4 ⊢
    have g6 := right_ne_zero_of_mul g4
    field_simp
    ring⟩

end OSR.Rubi
