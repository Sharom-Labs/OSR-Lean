module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_03.ProofsRule001OfPowerOfLinearInArctanhAndLinearByReduction
public import OSR.Rubi.Chapter07.Section07_03_03.StatedRules001To022
public import OSR.Toolkit.LinearDenominatorLogCut
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Toolkit.ArctanhParts
import OSR.Toolkit.CutResultSeveral
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmSlopes
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Inverse hyperbolic reductions with independent linear denominators -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The slope of the denominator is independent of the inverse-function scale. -/
def rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator : CalculusRule :=
  { rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction with
    id := "integration.rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator"
    offCutComplex := [linearDenominatorLogArgument]
    description := "Inverse hyperbolic reduction with independent denominator"
    conditions := [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

def rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator.heads : List HeadSemantics := []

theorem rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator.heads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator.heads])
    (fun E _ => branchCutsAreThin_linearDenominatorLogArgument branchCutsAreThin_nil fun env t h => by
      simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction] at h
      read_rule at h
      exact h.2) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    simp only [linearDenominatorLogArgument] at hcut
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    obtain ⟨d0, e0⟩ := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
    have sl := hasLogarithmicDerivativeAt_two_div_one_add_mul_div d0 u0
    have dl := (IsLogarithmOn.complex_ln_slitPlane E).hasDerivAt_comp_of_hasLogarithmicDerivativeAt sl hcut
    have hl : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := ln_defined_of_mem_slitPlane E hcut
    have r0 := (hasLogarithmicDerivativeAt_one_add_mul_div d0 u0).1
    refine ⟨_, fun s => if s = "I1" then env "b" * env "c" * env "p" * (env "e")⁻¹ else 0, _, fun v z => by simp only [ite_true, String.reduceEq, ite_false]; ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro
    · repeat' first | assumption | apply And.intro
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") = N
      generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
      field_simp
      ring

theorem rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator.heads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator .complex := .of_off_all_cuts (by decide) rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator_holds_off_all_cuts

/-- On the real line, the logarithm of the absolute value also covers a negative argument. -/
def rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominatorRealForm : CalculusRule := { rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction with
  id := "integration.rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominatorRealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []
  description := "Real inverse hyperbolic reduction with independent denominator"
  conditions := [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

def rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominatorRealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominatorRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominatorRealForm.heads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominatorRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominatorRealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominatorRealForm, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    obtain ⟨d0, e0⟩ := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : P.powDefined (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") := by tauto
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
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p") = N
    generalize P.pow (env "a" + env "b" * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

/-- The slope of the denominator is independent of the inverse-function scale. -/
def rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominator : CalculusRule :=
  { rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01 with
    id := "integration.rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominator"
    offCutComplex := [linearDenominatorLogArgument]
    description := "Inverse hyperbolic reduction with independent denominator"
    conditions := [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

def rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominator.heads : List HeadSemantics := []

theorem rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominator.heads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominator .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator_holds_off_all_cuts

/-- On the real line, the logarithm of the absolute value also covers a negative argument. -/
def rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm : CalculusRule := { rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01 with
  id := "integration.rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []
  description := "Real inverse hyperbolic reduction with independent denominator"
  conditions := [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

def rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm.heads rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm .real :=
  rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominatorRealForm_holds_real

/-- The slope of the denominator is independent of the inverse-function scale. -/
def rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator : CalculusRule :=
  { rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction with
    id := "integration.rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator"
    offCutComplex := [linearDenominatorLogArgument]
    description := "Inverse hyperbolic reduction with independent denominator"
    conditions := [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

def rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator.heads : List HeadSemantics := []

theorem rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator.heads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator.heads])
    (fun E _ => branchCutsAreThin_linearDenominatorLogArgument branchCutsAreThin_nil fun env t h => by
      simp only [rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction] at h
      read_rule at h
      exact h.2) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    simp only [linearDenominatorLogArgument] at hcut
    read_rule at hc ht hcut ⊢
    generalize PowerExtension.complexWithHeads E = P at *
    obtain ⟨d0, e0⟩ := hc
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
    · repeat' first | assumption | apply And.intro
    · repeat' first | assumption | apply And.intro
    · beta_reduce
      simp only [ite_true, String.reduceEq, ite_false]
      generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N
      generalize P.pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).fn .arctanh (env "c" * t)⁻¹) (env "p" + -1 * 1) = M
      field_simp
      ring

theorem rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator.heads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator .complex := .of_off_all_cuts (by decide) rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator_holds_off_all_cuts

/-- On the real line, the logarithm of the absolute value also covers a negative argument. -/
def rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominatorRealForm : CalculusRule := { rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction with
  id := "integration.rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominatorRealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []
  description := "Real inverse hyperbolic reduction with independent denominator"
  conditions := [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

def rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominatorRealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominatorRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominatorRealForm.heads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominatorRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominatorRealForm.heads], fun E _ => by
    have L := InterpretationLaws.realWithHeads E
    have ic := InverseFunctionDerivativeLaws.real_with_heads E
    refine L.one_integral_reduction_holds fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominatorRealForm, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExtension.realWithHeads E = P at *
    obtain ⟨d0, e0⟩ := hc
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

/-- The slope of the denominator is independent of the inverse-function scale. -/
def rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominator : CalculusRule :=
  { rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01 with
    id := "integration.rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominator"
    offCutComplex := [linearDenominatorLogArgument]
    description := "Inverse hyperbolic reduction with independent denominator"
    conditions := [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

def rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominator.heads : List HeadSemantics := []

theorem rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominator.heads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominator .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator_holds_off_all_cuts

/-- On the real line, the logarithm of the absolute value also covers a negative argument. -/
def rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm : CalculusRule := { rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01 with
  id := "integration.rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []
  description := "Real inverse hyperbolic reduction with independent denominator"
  conditions := [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

def rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm.heads rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm .real :=
  rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominatorRealForm_holds_real

/-- The integer-exponent reduction, including zero bases for positive exponents. -/
def rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator : CalculusRule := { rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate with
  id := "integration.rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  description := "Real integer inverse hyperbolic reduction with independent denominator"
  conditions := [.int (.var "p"), .gt (.var "p") (.int 0), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

/-- The integer-exponent reduction, including zero bases for positive exponents. -/
def rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerateIndependentDenominator : CalculusRule := { rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerate with
  id := "integration.rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerateIndependentDenominator"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  description := "Real integer inverse hyperbolic reduction with independent denominator"
  conditions := [.int (.var "p"), .gt (.var "p") (.int 0), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0)] }

theorem rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator_holds_real_integer_exponents : rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator.conditions rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator.body
    rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator.result rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator.integrals
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have ep1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hlin (w : ℝ) (h0 : env "d" + env "e" * w ≠ 0) :
      1 + env "e" * w * (env "d")⁻¹ ≠ 0 :=
    (hasLogarithmicDerivativeAt_one_add_mul_div hd h0).1
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator.body →
      env "d" + env "e" * w ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, hk0, Toolkit.intValue_real_neg_one] at h
    tauto
  obtain ⟨hL0, h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hw1, hw2⟩ := hD w hw
    have hq := Section07_03.one_sub_mul_sq_ne_zero hw1 hw2
    have hl := hlin w hw0
    simp [Defined, eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1', hw1, hw2, hl, hl, hd,
      sub_eq_add_neg] at hq ⊢
    exact hq
  · filter_upwards [hF] with w hw
    obtain ⟨hw0, hw1, hw2⟩ := hD w hw
    have hl := hlin w hw0
    simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, he, hd, hk0, hw1, hw2,
      hl, hl]
  · simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
          Real.log |2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹| * (1 - env "c" ^ 2 * t ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator.integrals.map (·.1)) Φ
        "x" w) rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator.result) =
        fun w => -(env "a" + env "b" * Real.artanh (env "c" * w)) ^ k *
            Real.log |2 * (1 + env "e" * w * (env "d")⁻¹)⁻¹| * (env "e")⁻¹ +
          env "b" * env "c" * env "p" * (env "e")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator.body =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (env "d" + env "e" * t)⁻¹ := by
      simp [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    simp only [Real.log_abs] at hΦ' ⊢
    have hl := hlin t hL0
    have hA := ((Section07_03.hasDerivAt_artanh_mul h1 h2).const_mul (env "b")).const_add (env "a")
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    have hU : HasDerivAt (fun w => 1 + env "e" * w * (env "d")⁻¹) (env "e" * (env "d")⁻¹) t := by
      have := (((hasDerivAt_id' t).const_mul (env "e")).mul_const (env "d")⁻¹).const_add 1
      simpa using this
    have hLg := ((hU.inv hl).const_mul 2).log
      (by positivity : (2 : ℝ) * (1 + env "e" * t * (env "d")⁻¹)⁻¹ ≠ 0)
    refine (((hQ.neg.mul hLg).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.inv_apply, Function.comp_apply, Real.log_abs]
    have hkr : ((k : ℤ) : ℝ) = env "p" := hp.symm
    rw [hkr]
    have hD' := Section07_03.one_sub_mul_sq_ne_zero h1 h2
    have hD'' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD'
    have hl' : env "d" + env "e" * t ≠ 0 := hL0
    have hl'' : 1 + env "e" * t * (env "d")⁻¹ ≠ 0 := hl
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = R1
    generalize Real.log (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) = L
    field_simp
    ring

theorem rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerateIndependentDenominator_holds_real_integer_exponents :
    rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerateIndependentDenominator.Holds .real :=
  rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator_holds_real_integer_exponents

-- Use a nonzero inverse-function coefficient and fix its power base to 1 at the sample point.
private def independentHyperbolicSampleComplex (reciprocal : Bool) : String → ℂ
  | "a" => 1 - FieldInterpretation.complex.fn .arctanh (1 / 2)
  | "x" => if reciprocal then 2 else 1 / 2
  | "e" => 3
  | _ => 1

private theorem hyperbolic_denominator_instance_complex_1 :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := independentHyperbolicSampleComplex false
    let r := rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction.conditions[0]! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, linearDenominatorLogArgument]
  read_rule
  norm_num [independentHyperbolicSampleComplex, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem hyperbolic_denominator_instance_complex_3 :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := independentHyperbolicSampleComplex false
    let r := rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominator
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01.conditions[0]! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, linearDenominatorLogArgument]
  read_rule
  norm_num [independentHyperbolicSampleComplex, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem hyperbolic_denominator_instance_complex_5 :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := independentHyperbolicSampleComplex true
    let r := rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction.conditions[0]! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominator, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, linearDenominatorLogArgument]
  read_rule
  norm_num [independentHyperbolicSampleComplex, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem hyperbolic_denominator_instance_complex_7 :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := independentHyperbolicSampleComplex true
    let r := rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominator
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01.conditions[0]! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominator, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, linearDenominatorLogArgument]
  read_rule
  norm_num [independentHyperbolicSampleComplex, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

-- Use a nonzero inverse-function coefficient and fix its power base to 1 at the sample point.
private def independentHyperbolicSampleReal (reciprocal : Bool) : String → ℝ
  | "a" => 1 - FieldInterpretation.real.fn .arctanh (-1 / 2)
  | "x" => if reciprocal then -2 else -1 / 2
  | "e" => 3
  | _ => 1

private theorem hyperbolic_denominator_instance_real_2 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := independentHyperbolicSampleReal false
    let r := rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominatorRealForm
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction.conditions[0]! := by
  dsimp only
  simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionIndependentDenominatorRealForm, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReduction, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [independentHyperbolicSampleReal, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem hyperbolic_denominator_instance_real_4 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := independentHyperbolicSampleReal false
    let r := rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01.conditions[0]! := by
  dsimp only
  simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [independentHyperbolicSampleReal, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem hyperbolic_denominator_instance_real_6 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := independentHyperbolicSampleReal true
    let r := rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominatorRealForm
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction.conditions[0]! := by
  dsimp only
  simp only [rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionIndependentDenominatorRealForm, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReduction, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [independentHyperbolicSampleReal, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem hyperbolic_denominator_instance_real_8 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := independentHyperbolicSampleReal true
    let r := rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01.conditions[0]! := by
  dsimp only
  simp only [rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01IndependentDenominatorRealForm, rubi07_03_03Rule002PowerOfLinearInArccothOverLinearReductionCopyFrom07_03_01, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [independentHyperbolicSampleReal, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem hyperbolic_denominator_instance_real_9 :
    let I := FieldInterpretation.real
    let env := independentHyperbolicSampleReal false
    let r := rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator
    (∀ c ∈ r.conditions, Condition.Holds I env c) ∧
      Defined I env r.body ∧
      ¬ Condition.Holds I env rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate.conditions[2]! := by
  dsimp only
  simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01NondegenerateIndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionCopyFrom07_03_01Nondegenerate, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num [Condition.Holds, Defined, eval, independentHyperbolicSampleReal, FieldInterpretation.real,
    Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, intValue?_eq_some_iff]

private theorem hyperbolic_denominator_instance_real_10 :
    let I := FieldInterpretation.real
    let env := independentHyperbolicSampleReal false
    let r := rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerateIndependentDenominator
    (∀ c ∈ r.conditions, Condition.Holds I env c) ∧
      Defined I env r.body ∧
      ¬ Condition.Holds I env rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerate.conditions[2]! := by
  dsimp only
  simp only [rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerateIndependentDenominator, rubi07_03_03Rule001PowerOfLinearInArctanhOverLinearReductionNondegenerate, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num [Condition.Holds, Defined, eval, independentHyperbolicSampleReal, FieldInterpretation.real,
    Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, intValue?_eq_some_iff]

end OSR.Rubi
