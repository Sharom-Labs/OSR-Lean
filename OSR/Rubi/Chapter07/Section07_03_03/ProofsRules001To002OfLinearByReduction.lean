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

/-! # Rubi section .3.3: integration by parts with a logarithm in the result, over ℝ and over ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01.heads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
    have hs : 0 < 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹ := by
      have h2 : (env "e" * t * (env "d")⁻¹ - env "c" * t) * (env "e" * t * (env "d")⁻¹ + env "c" * t) = 0 := by
        field_simp
        linear_combination -t ^ 2 * k
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 + env "c" * t := by linear_combination h3
        rw [h4]
        have h5 : -1 < env "c" * t := hT.1
        have h6 : 0 < 1 + env "c" * t := by linarith
        positivity
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 - env "c" * t := by linear_combination h3
        rw [h4]
        have h5 : env "c" * t < 1 := hT.2
        have h6 : 0 < 1 - env "c" * t := by linarith
        positivity
    have dl : HasDerivAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).ln (2 * (1 + env "e" * v * (env "d")⁻¹)⁻¹)) _ t :=
      ((Real.hasDerivAt_log hs.ne').comp t (hasLogarithmicDerivativeAt_two_div_one_add_mul_div d0 u0).2).congr_deriv (by
        rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul])
    have hl : (FieldInterpretation.real.withHeadInterpretation E).lnDefined (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := hs
    have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
    refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => by ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") = N
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

theorem rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01.heads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01.heads], fun E _ => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.complexWithHeads E = P at *
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
    have hs : 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹ ∈ Complex.slitPlane := by
      have h2 : (env "e" * t * (env "d")⁻¹ - env "c" * t) * (env "e" * t * (env "d")⁻¹ + env "c" * t) = 0 := by
        field_simp
        linear_combination -t ^ 2 * k
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 + env "c" * t := by linear_combination h3
        rw [h4]
        exact two_mul_inv_mem_slitPlane hT.1
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 - env "c" * t := by linear_combination h3
        rw [h4]
        exact two_mul_inv_mem_slitPlane hT.2
    have dl := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt (hasLogarithmicDerivativeAt_two_div_one_add_mul_div d0 u0) hs
    have hl := ln_defined_of_mem_slitPlane E hs
    have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
    refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => by ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") = N
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

theorem rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction.heads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
    have hs : 0 < 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹ := by
      have h2 : (env "e" * t * (env "d")⁻¹ - env "c" * t) * (env "e" * t * (env "d")⁻¹ + env "c" * t) = 0 := by
        field_simp
        linear_combination -t ^ 2 * k
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 + env "c" * t := by linear_combination h3
        rw [h4]
        have h5 : -1 < env "c" * t := hT.1
        have h6 : 0 < 1 + env "c" * t := by linarith
        positivity
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 - env "c" * t := by linear_combination h3
        rw [h4]
        have h5 : env "c" * t < 1 := hT.2
        have h6 : 0 < 1 - env "c" * t := by linarith
        positivity
    have dl : HasDerivAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).ln (2 * (1 + env "e" * v * (env "d")⁻¹)⁻¹)) _ t :=
      ((Real.hasDerivAt_log hs.ne').comp t (hasLogarithmicDerivativeAt_two_div_one_add_mul_div d0 u0).2).congr_deriv (by
        rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul])
    have hl : (FieldInterpretation.real.withHeadInterpretation E).lnDefined (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := hs
    have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
    refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => by ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") = N
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

theorem rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction.heads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction.heads], fun E _ => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.complexWithHeads E = P at *
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
    have hs : 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹ ∈ Complex.slitPlane := by
      have h2 : (env "e" * t * (env "d")⁻¹ - env "c" * t) * (env "e" * t * (env "d")⁻¹ + env "c" * t) = 0 := by
        field_simp
        linear_combination -t ^ 2 * k
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 + env "c" * t := by linear_combination h3
        rw [h4]
        exact two_mul_inv_mem_slitPlane hT.1
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 - env "c" * t := by linear_combination h3
        rw [h4]
        exact two_mul_inv_mem_slitPlane hT.2
    have dl := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt (hasLogarithmicDerivativeAt_two_div_one_add_mul_div d0 u0) hs
    have hl := ln_defined_of_mem_slitPlane E hs
    have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
    refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => by ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") = N
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01.heads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01.heads])
    (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01] at hc ht
      read_rule at hc ht ⊢
      obtain ⟨k, e0⟩ := hc
      have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      obtain ⟨m1, m2⟩ := (hasLogarithmicDerivativeAt_two_div_one_add_mul_div d0 u0).hasDerivAt_and_ne_zero (neg_ne_zero.2 (mul_ne_zero e0 (inv_ne_zero u0)))
      have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
    have sl := hasLogarithmicDerivativeAt_two_div_one_add_mul_div d0 u0
    have dl := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt sl hcut
    have hl : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := ln_defined_of_mem_slitPlane E hcut
    have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
    refine ⟨_, fun s => if s = "I1" then env "b" * env "c" * env "p" * (env "e")⁻¹ else 0, _, fun v z => by simp only [ite_true, String.reduceEq, ite_false]; ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N
      generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p" + -1 * 1) = M
      field_simp
      ring

/-- `rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01` with `ln|u|` for `ln(u)`, for ℝ. -/
def rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01RealForm : CalculusRule := {rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01 with
  id := rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01.id ++ "RealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01RealForm` uses. -/
def rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01RealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01RealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01RealForm.heads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01RealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01RealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01RealForm, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
    have sl := hasLogarithmicDerivativeAt_two_div_one_add_mul_div d0 u0
    have dl := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt sl sl.1
    have hl : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹)) := (ln_defined_abs_real E _).2 sl.1
    have hla : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := abs_defined_real E _
    have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
    refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => by ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction.heads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_of_deriv fun env hc t ht => by
      simp only [rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction] at hc ht
      read_rule at hc ht ⊢
      obtain ⟨k, e0⟩ := hc
      have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      obtain ⟨m1, m2⟩ := (hasLogarithmicDerivativeAt_two_div_one_add_mul_div d0 u0).hasDerivAt_and_ne_zero (neg_ne_zero.2 (mul_ne_zero e0 (inv_ne_zero u0)))
      have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
    have sl := hasLogarithmicDerivativeAt_two_div_one_add_mul_div d0 u0
    have dl := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt sl hcut
    have hl : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := ln_defined_of_mem_slitPlane E hcut
    have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
    refine ⟨_, fun s => if s = "I1" then env "b" * env "c" * env "p" * (env "e")⁻¹ else 0, _, fun v z => by simp only [ite_true, String.reduceEq, ite_false]; ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N
      generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p" + -1 * 1) = M
      field_simp
      ring

/-- `rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction` with `ln|u|` for `ln(u)`, for ℝ. -/
def rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionRealForm : CalculusRule := {rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction with
  id := rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction.id ++ "RealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionRealForm` uses. -/
def rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionRealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionRealForm.heads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionRealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionRealForm, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
    have sl := hasLogarithmicDerivativeAt_two_div_one_add_mul_div d0 u0
    have dl := (IsLogarithmOn.real_ln_abs E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt sl sl.1
    have hl : (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹)) := (ln_defined_abs_real E _).2 sl.1
    have hla : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := abs_defined_real E _
    have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
    refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => by ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

end OSR.Rubi
