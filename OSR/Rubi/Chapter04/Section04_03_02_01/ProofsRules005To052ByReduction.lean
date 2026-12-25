module

public import OSR.FractionalPower.HalfPowers
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To058
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
public import OSR.Rubi.Chapter04.Section04_03_04_02.StatedRules001To023
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter04.Section04_03.Lemmas
import OSR.Rubi.Chapter04.Section04_03_02_01.Lemmas
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion_holds_complex_integer_exponents : rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.Holds .complex := by
  intro env gs t source
  have g0 := gs _ (show rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.conditions[0]! ∈ rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.conditions by simp [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,Condition.Holds] at g0
  have g1 := gs _ (show rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.conditions[1]! ∈ rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.conditions by simp [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,Condition.Holds] at g1
  have g2 := gs _ (show rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.conditions[2]! ∈ rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.conditions by simp [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,Condition.Holds] at g2
  have nz : env "a"*env "c"+-(env "b"*env "d") ≠ 0 := by
    intro h
    apply g2
    have hb : env "b" ≠ 0 := by
      intro q
      rw [q] at g1
      have ha : env "a"=0 := by simpa using g1
      simp [ha,q] at g0
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hb)
    linear_combination (env "c")^2*g1 - (env "a"*env "c"+env "b"*env "d")*h
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm] at H
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;> norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm] at hv ⊢ <;> tauto
  · filter_upwards with v
    norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm]
    exact nz
  · have s1 := slopes _ (show rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.integrals[0]! ∈ rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.integrals by simp [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
    have s2 := slopes _ (show rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.integrals[1]! ∈ rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.integrals by simp [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
    norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm,-mul_inv_rev] at s1 s2 ⊢
    have d := (s1.const_mul ((env "a")*(env "a"*env "c"+-(env "b"*env "d"))⁻¹)).add ((s2.const_mul ((env "d")*(env "a"*env "c"+-(env "b"*env "d"))⁻¹)).neg)
    convert d using 1
    all_goals
      have h := source.self_of_nhds
      norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm] at h
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := { rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction with id := rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate",conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)), (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)), (.gt (.var "m") (.int 2)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "m")))] ++ [(.ne (.var "d") (.int 0)), (.ne (.var "f") (.int 0))] }

def rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := { rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction with id := rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate",conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)), (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)), (.gt (.int (-1)) (.var "m")), (.gt (.var "n") (.int 0)), (.int (.app2 .mul (.int 2) (.var "m")))] ++ [(.ne (.var "f") (.int 0))] }

def rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := { rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction with id := rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate",conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)), (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)), (.gt (.var "m") (.int 1)), (.gt (.var "n") (.int 0)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  have ixm1 : intValue? (env "m"+(-3:ℝ))=some (m+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have ixm2 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have ixm3 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have ixn5 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.conditions[0]! ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5,Condition.Holds] at g0
  have g1 := gs _ (show rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.conditions[1]! ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5,Condition.Holds] at g1
  have g2 := gs _ (show rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.conditions[2]! ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5,Condition.Holds] at g2
  have g3 := gs _ (show rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.conditions[3]! ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5,Condition.Holds] at g3
  have boundm : 2 < m := by rw [em] at g3;exact_mod_cast g3
  have g4 := gs _ (show rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.conditions[4]! ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5,Condition.Holds] at g4
  have boundn : n < -1 := by rw [en] at g4;exact_mod_cast g4
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hd
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hz : env "n"+1 ≠ 0 := by linarith
  have H := source.self_of_nhds
  norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5] at H
  have hc : Real.cos (env "e"+env "f"*t) ≠ 0 := by tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.integrals[0]! ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.integrals by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate])
    norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm1,ixm2,ixm3,ixn5,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have tanD : HasDerivAt (fun z:ℝ=>Real.tan (env "e"+env "f"*z)) ((1+(Real.tan (env "e"+env "f"*t))^2)*env "f") t := by
      apply ((Real.hasDerivAt_tan hc).comp t phase).congr_deriv
      congr 1
      exact (div_eq_iff (pow_ne_zero 2 hc)).2 (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    have binm := (tanD.const_mul (env "b")).const_add (env "a")
    have powm := Toolkit.hasDerivAt_zpow_succ binm (m+(-3)) (fun h => by dsimp; grind)
    rw [show (m+(-3))+1=(m+(-2)) by omega] at powm
    have binn := (tanD.const_mul (env "d")).const_add (env "c")
    have pown := Toolkit.hasDerivAt_zpow_succ binn n (fun h => by dsimp; grind)
    rw [show n+1=(n+(1)) by omega] at pown
    have D := (((powm.const_mul (((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))^2))).mul pown).mul_const (((env "d")*(env "f")*((env "n")+(1:ℝ))*(((env "c")^2)+((env "d")^2)))⁻¹)).add ((slope.const_mul ((1:ℝ)*(((env "d")*((env "n")+(1:ℝ))*(((env "c")^2)+((env "d")^2)))⁻¹))).neg)
    convert D using 1
    · funext z; dsimp [Function.comp]; ring
    ·
      have stm1 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) (m+(-3)) (fun h => by grind)
      rw [show (m+(-3))+1=(m+(-2)) by omega] at stm1
      have stm2 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) (m+(-2)) (fun h => by grind)
      rw [show (m+(-2))+1=(m+(-1)) by omega] at stm2
      have stm3 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) (m+(-1)) (fun h => by grind)
      rw [show (m+(-1))+1=m by omega] at stm3
      simp only [stm3,stm2,stm1]
      generalize (env "a"+env "b"*(Real.tan (env "e"+env "f"*t)))^(m+(-3)) = Vm
      have stn4 := Toolkit.zpow_succ_eq_mul (env "c"+env "d"*(Real.tan (env "e"+env "f"*t))) n (fun h => by grind)
      simp only [stn4]
      generalize (env "c"+env "d"*(Real.tan (env "e"+env "f"*t)))^n = Vn
      simp only [Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      rw [←em,←en]
      field_simp [*]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  have ixm5 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have ixn3 : intValue? (env "n"+(-1:ℝ))=some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction.conditions[0]! ∈ rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm5,ixn3,Condition.Holds] at g0
  have g1 := gs _ (show rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction.conditions[1]! ∈ rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm5,ixn3,Condition.Holds] at g1
  have g2 := gs _ (show rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction.conditions[2]! ∈ rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm5,ixn3,Condition.Holds] at g2
  have g3 := gs _ (show rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction.conditions[3]! ∈ rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm5,ixn3,Condition.Holds] at g3
  have boundm : m < -1 := by rw [em] at g3;exact_mod_cast g3
  have g4 := gs _ (show rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction.conditions[4]! ∈ rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm5,ixn3,Condition.Holds] at g4
  have boundn : 0 < n := by rw [en] at g4;exact_mod_cast g4
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hz : env "m"+1 ≠ 0 := by linarith
  have H := source.self_of_nhds
  norm_num [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm5,ixn3] at H
  have hc : Real.cos (env "e"+env "f"*t) ≠ 0 := by tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    norm_num [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm5,ixn3] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    norm_num [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm5,ixn3] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction.integrals[0]! ∈ rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate.integrals by simp [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate])
    norm_num [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm5,ixn3,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have tanD : HasDerivAt (fun z:ℝ=>Real.tan (env "e"+env "f"*z)) ((1+(Real.tan (env "e"+env "f"*t))^2)*env "f") t := by
      apply ((Real.hasDerivAt_tan hc).comp t phase).congr_deriv
      congr 1
      exact (div_eq_iff (pow_ne_zero 2 hc)).2 (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    have binm := (tanD.const_mul (env "b")).const_add (env "a")
    have powm := Toolkit.hasDerivAt_zpow_succ binm m (fun h => by dsimp; grind)
    rw [show m+1=(m+(1)) by omega] at powm
    have binn := (tanD.const_mul (env "d")).const_add (env "c")
    have pown := Toolkit.hasDerivAt_zpow_succ binn (n+(-1)) (fun h => by dsimp; grind)
    rw [show (n+(-1))+1=n by omega] at pown
    have D := (((powm.const_mul ((env "b"))).mul pown).mul_const (((env "f")*((env "m")+(1:ℝ))*(((env "a")^2)+((env "b")^2)))⁻¹)).add ((slope.const_mul ((1:ℝ)*((((env "m")+(1:ℝ))*(((env "a")^2)+((env "b")^2)))⁻¹))))
    convert D using 1
    · funext z; dsimp [Function.comp]; ring
    ·
      have stm4 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) m (fun h => by grind)
      simp only [stm4]
      generalize (env "a"+env "b"*(Real.tan (env "e"+env "f"*t)))^m = Vm
      have stn3 := Toolkit.zpow_succ_eq_mul (env "c"+env "d"*(Real.tan (env "e"+env "f"*t))) (n+(-1)) (fun h => by grind)
      rw [show (n+(-1))+1=n by omega] at stn3
      simp only [stn3]
      generalize (env "c"+env "d"*(Real.tan (env "e"+env "f"*t)))^(n+(-1)) = Vn
      simp only [Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      rw [←em,←en]
      field_simp [*]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  have ixm2 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have ixm3 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have ixn3 : intValue? (env "n"+(-1:ℝ))=some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.conditions[0]! ∈ rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3,Condition.Holds] at g0
  have g1 := gs _ (show rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.conditions[1]! ∈ rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3,Condition.Holds] at g1
  have g2 := gs _ (show rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.conditions[2]! ∈ rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3,Condition.Holds] at g2
  have g3 := gs _ (show rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.conditions[3]! ∈ rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3,Condition.Holds] at g3
  have boundm : 1 < m := by rw [em] at g3;exact_mod_cast g3
  have g4 := gs _ (show rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.conditions[4]! ∈ rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction])
  norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3,Condition.Holds] at g4
  have boundn : 0 < n := by rw [en] at g4;exact_mod_cast g4
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hz : env "m"+env "n"+(-1) ≠ 0 := by linarith
  have H := source.self_of_nhds
  norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3] at H
  have hc : Real.cos (env "e"+env "f"*t) ≠ 0 := by tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.integrals[0]! ∈ rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.integrals by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate])
    norm_num [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction,rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,ixm2,ixm3,ixn3,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have tanD : HasDerivAt (fun z:ℝ=>Real.tan (env "e"+env "f"*z)) ((1+(Real.tan (env "e"+env "f"*t))^2)*env "f") t := by
      apply ((Real.hasDerivAt_tan hc).comp t phase).congr_deriv
      congr 1
      exact (div_eq_iff (pow_ne_zero 2 hc)).2 (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    have binm := (tanD.const_mul (env "b")).const_add (env "a")
    have powm := Toolkit.hasDerivAt_zpow_succ binm (m+(-2)) (fun h => by dsimp; grind)
    rw [show (m+(-2))+1=(m+(-1)) by omega] at powm
    have binn := (tanD.const_mul (env "d")).const_add (env "c")
    have pown := Toolkit.hasDerivAt_zpow_succ binn (n+(-1)) (fun h => by dsimp; grind)
    rw [show (n+(-1))+1=n by omega] at pown
    have D := (((powm.const_mul ((env "b"))).mul pown).mul_const (((env "f")*((env "m")+(env "n")+((-1:ℝ)*(1:ℝ))))⁻¹)).add ((slope.const_mul ((1:ℝ)*(((env "m")+(env "n")+((-1:ℝ)*(1:ℝ)))⁻¹))))
    convert D using 1
    · funext z; dsimp [Function.comp]; ring
    ·
      have stm2 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) (m+(-2)) (fun h => by grind)
      rw [show (m+(-2))+1=(m+(-1)) by omega] at stm2
      have stm3 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*(Real.tan (env "e"+env "f"*t))) (m+(-1)) (fun h => by grind)
      rw [show (m+(-1))+1=m by omega] at stm3
      simp only [stm3,stm2]
      generalize (env "a"+env "b"*(Real.tan (env "e"+env "f"*t)))^(m+(-2)) = Vm
      have stn3 := Toolkit.zpow_succ_eq_mul (env "c"+env "d"*(Real.tan (env "e"+env "f"*t))) (n+(-1)) (fun h => by grind)
      rw [show (n+(-1))+1=n by omega] at stn3
      simp only [stn3]
      generalize (env "c"+env "d"*(Real.tan (env "e"+env "f"*t)))^(n+(-1)) = Vn
      simp only [Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      rw [←em,←en]
      field_simp [*]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction_holds_only_if_d_ne_zero (extra : List Condition)
    (valid : ReductionHolds .real "x" (rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.conditions ++ extra) rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.body rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.result rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.body) : env "d" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Toolkit.exists_result_defined_of_one_integral_reduction_real rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.body rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.result rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.integrals[0]!.2 _ valid env gs t hs
  norm_num [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues] at H
  tauto

theorem rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction_holds_only_if_d_ne_zero (extra : List Condition)
    (valid : ReductionHolds .real "x" (rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.conditions ++ extra) rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.body rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.result rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.body) : env "d" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Toolkit.exists_result_defined_of_one_integral_reduction_real rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.body rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.result rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.integrals[0]!.2 _ valid env gs t hs
  norm_num [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues] at H
  tauto

theorem rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_only_if_d_ne_zero (extra : List Condition)
    (valid : ReductionHolds .real "x" (rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.conditions ++ extra) rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.body rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.result rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.body) : env "d" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Toolkit.exists_result_defined_of_one_integral_reduction_real rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.body rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.result rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.integrals[0]!.2 _ valid env gs t hs
  norm_num [rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues] at H
  tauto

end

section
open OSR OSR.Calculus

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

/-- Over ℂ, a square root defined near `t` (radicand off the negative reals or zero) has its
radicand off the cut at `t` unless the radicand has a double zero there: a radicand with a
simple zero at `t` takes negative real values arbitrarily close to `t`. -/
theorem Section04_03_02_01.mem_slitPlane_of_eventually_mem_or_eq_zero {u : ℂ → ℂ} {u' t : ℂ} (hu : HasStrictDerivAt u u' t)
    (h : ∀ᶠ v in 𝓝 t, u v ∈ Complex.slitPlane ∨ u v = 0) (h0 : u t = 0 → u' ≠ 0) :
    u t ∈ Complex.slitPlane := by
  rcases h.self_of_nhds with hs | hz
  · exact hs
  · exfalso
    have hmap := hu.map_nhds_eq (h0 hz)
    have h' : ∀ᶠ w in 𝓝 (u t), w ∈ Complex.slitPlane ∨ w = 0 := by
      rw [← hmap]; exact Filter.eventually_map.2 h
    rw [hz] at h'
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h'
    have hw := hball (y := ((-(ε / 2) : ℝ) : ℂ)) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      linarith)
    rcases hw with hw | hw
    · rw [Complex.mem_slitPlane_iff] at hw
      simp at hw
      linarith
    · have : (-(ε / 2) : ℝ) = 0 := by exact_mod_cast hw
      linarith

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion_holds_complex_integer_exponents : rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion.conditions rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion.body rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion.result rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | (rw [Complex.sin_add (env "c")] <;> ring1)
      | (rw [Complex.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.conditions rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.body rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.result rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (((env "a" * env "c") + ((-1 : ℝ) * env "b" * env "d")) * ((((env "a" ^ 2) + (env "b" ^ 2)) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)).add (hΦ1.const_mul ((env "b" ^ 2) * ((((env "b" * env "c") + ((-1 : ℝ) * env "a" * env "d")) * ((env "a" ^ 2) + (env "b" ^ 2))))⁻¹))).add (hΦ2.const_mul ((-1 : ℝ) * (env "d" ^ 2) * ((((env "b" * env "c") + ((-1 : ℝ) * env "a" * env "d")) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.conditions rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.body rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.result rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (((env "a" * env "c") + ((-1 : ℂ) * env "b" * env "d")) * ((((env "a" ^ 2) + (env "b" ^ 2)) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)).add (hΦ1.const_mul ((env "b" ^ 2) * ((((env "b" * env "c") + ((-1 : ℂ) * env "a" * env "d")) * ((env "a" ^ 2) + (env "b" ^ 2))))⁻¹))).add (hΦ2.const_mul ((-1 : ℂ) * (env "d" ^ 2) * ((((env "b" * env "c") + ((-1 : ℂ) * env "a" * env "d")) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_03_02_01Rule052OneOverTwoFactorsOfLinearInTanReduction, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.sinh_eq, Complex.cosh_eq, Complex.tanh_eq_sinh_div_cosh, Complex.exp_neg, mul_add, two_mul,
          Complex.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section04_03_02_01.exists_intValue_two_mul_two : ∃ n, intValue? (2 * 2 : ℂ) = some n := Toolkit.exists_intValue_of_eq_intCast _ 4 (by norm_num)

theorem Section04_03_02_01.exists_intValue_neg_two_mul_two : ∃ n, intValue? (-(2 * 2) : ℂ) = some n := Toolkit.exists_intValue_of_eq_intCast _ (-4) (by norm_num)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.2.1 #43: splitting into two integrals. -/
theorem rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.conditions rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.body
      rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.result rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb4.self_of_nhds
  have hg1 : ¬a * c + -(b * d) = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + d ^ 2 = w2 at *
  generalize hw3 : a * c + -(b * d) = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz4
  clear hn1 hn2 hg1 hb20 hb40
  grind

theorem rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion_holds_complex : rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.HoldsForAllExponents .complex :=
  rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

omit [CharZero 𝕜] in
/-- 4.3.2.1 #46: lowering `m` by 3 and raising `n` by 1. -/
theorem rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.conditions
      rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.body
      rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, hl1, -, hn4, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2k := hb2.mono fun x h => Toolkit.pow_defined_add_neg_three K h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2n.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.tan (e + f * v)) hb4p.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40, Toolkit.pow_add_neg_three K _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn1 hn2 hn3 hn4 hn5 hg1 hb20 hb40 hl1
  grind

theorem rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_real : rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 4.3.2.1 #49: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate.conditions
      rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate.body
      rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, hn2, hn3, hl1, -, -, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.tan (e + f * v)) hb4.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : m + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn1 hn2 hn3 hn4 hg1 hb20 hb40 hl1
  grind

theorem rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate_holds_real : rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 4.3.2.1 #51: lowering `m` by 2 and `n` by 1. -/
theorem rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.conditions
      rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.body
      rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hx : ¬m + n + -1 = 0 := ord2.2.2.2 _ _ hcs.2.2.2.1 hcs.2.2.2.2.1
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn1, hn2, hn3, hl1, -, -, hn4⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m + n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2m.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.tan (e + f * v)) hb4.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : m + n + -1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2 hz4
  clear hn1 hn2 hn3 hn4 hg1 hb20 hb40 hl1
  grind

theorem rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_real : rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_linear_exponents_ne_zero_of_order

theorem rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one
    Toolkit.complex_linear_exponents_ne_zero_of_order

/-- 4.3.2.1 #28 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -2 else if s = "n" then 1 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.two_is_nonneg_integer]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03_02_01.exists_intValue_neg_two, Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #29 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "n" then -2 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.two_is_nonneg_integer]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.exists_intValue_two, Section04_03_02_01.two_is_nonneg_integer, Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #30 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "n" then 2⁻¹ else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.two_is_nonneg_integer]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #31 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "n" then 2 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.two_is_nonneg_integer]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.exists_intValue_two, Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #33 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "n" then -1 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.two_is_nonneg_integer]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #34 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 2 else if s = "n" then -2 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.exists_intValue_two_mul_two, Section04_03_02_01.exists_intValue_neg_two_mul_two, Section04_03_02_01.two_is_nonneg_integer]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.exists_intValue_two, Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #37 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 2 else if s = "n" then 1 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.exists_intValue_two_mul_two, Section04_03_02_01.two_is_nonneg_integer]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.exists_intValue_two, Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #38 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.exists_intValue_neg_two, Section04_03_02_01.two_is_nonneg_integer]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
    exact (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.exists_intValue_two, Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #39 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else if s = "n" then 2 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.exists_intValue_neg_two, Section04_03_02_01.exists_intValue_two_mul_two, Section04_03_02_01.two_is_nonneg_integer]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.exists_intValue_two, Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #40 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else if s = "n" then 1 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.exists_intValue_neg_two, Section04_03_02_01.two_is_nonneg_integer]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #41 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "n" then 2 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.exists_intValue_two_mul_two, Section04_03_02_01.two_is_nonneg_integer]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #42 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "n" then -2 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.exists_intValue_neg_two, Section04_03_02_01.exists_intValue_neg_two_mul_two, Section04_03_02_01.two_is_nonneg_integer]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.exists_intValue_two, Section04_03_02_01.two_is_nonneg_integer, Section04_03.neg_one_not_nonneg_integer] at hG

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.2.1 #33: splitting into two integrals. -/
theorem rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansion.conditions
      rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansion.body rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansion.result
      rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hba0 := fc.tan_ne _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbd0 := fc.tan_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne_zero_of_root_ne_zero hbe.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hg1 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1 h2
  simp only [fc.tan_eq] at *
  generalize I.root (a + b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) 2 = z1 at *
  generalize I.root (c + d * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz3 : a + b * (sn1 * cs1⁻¹) = z3 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + d ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz3
  grind

theorem rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansion_holds_complex : rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansion.HoldsForAllExponents .complex :=
  rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex
    InverseFunctionDerivativeLaws.complex TrigAndExpLaws.complex

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution.x rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution.conditions rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution.body rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution.result
      rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution.integrals rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have he : env "a" ^ 2 + env "b" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 1) rfl)).2.2
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.mul (.var (m := "a") (by decide) (by decide)) (.var (m :=
      "b") (by decide) (by decide))) (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.tan u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.tan
      w) hφ0) ▸ K.base_ne_zero_of_pow_defined (m := "m") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨hcos, hcos, (env "a" + env "b" * I.tan u), (env "a" * env "b" ^ 2), 1, hr0,
      (mul_ne_zero h0a (pow_ne_zero 2 h0b)), one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb
      hc' ht hφ => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.tan u) (env "b" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.tan u) "x" = env "b" * I.tan u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.tan u := congrArg (fun w => env
      "b" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (P.pow (env "b") ((2 : ℤ) : 𝕜) + (env "a" * (env "b" * I.tan u))) = N.monomial (-1) 1 (-2)
      0 := N.mon_of_mul ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat, K.pow_two]
          linear_combination env "b" * I.tan u * he)
      hq
    have g2 : (env "a" + (env "b" * I.tan u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg2 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.tan w))) hφ).trans g2
    exact MonomialQuotientValue.congr (.div_factor_right (.mul (.shift_exponent (m := "m") (z := -1) K (.app2 _ (S.var (by decide))
      (.expression_to_variable (hT.trans hy.symm))) vg2 ⟨trivial, ⟨trivial, trivial⟩⟩ (show (env "m" + (((-1 : ℤ) :
      𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((-1 : ℤ) : 𝕜) from (by
          push_cast
          ring)))
      (.of_equalValues (.pow (.of_value ⟨trivial, ⟨⟨trivial, ((ConstantValue.inv K (.var (m := "b") (by decide) (by
      decide)) h0b) _ (.update (x := "x") (N := "I1") _)).1⟩, trivial⟩⟩ (.trans (show (env "c" +
      ((env "d" * P.pow (env "b") ((-1 : ℤ) : 𝕜)) * (env "b" * I.tan u))) = (env "c" + (env "d" *
      I.tan u)) from (by
          push_cast
          rw [K.pow_neg_one]
          field_simp))
      (congrArg (fun w => (env "c" + (env "d" * I.tan w))) hφ).symm)) (S.var (by decide)) (by
      decide)))) (.pow K ⟨⟨(definedWithPowers_square trivial), ⟨trivial, trivial⟩⟩, g1⟩ (.lit (-1)))) (by ring)
      (by ring) (by ring) (by ring)

theorem rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution .complex :=
  rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion.conditions rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion.body rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion.result rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, hq1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hn1 : a + b * I.tan (e + f * x) ≠ 0 := fun h => H5 (by
      linear_combination (c + d * I.tan (e + f * x)) * h)
  have hn2 : a + b * I.tan (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c + d * I.tan (e + f * x) ≠ 0 := fun h => H5 (by
      linear_combination (a + b * I.tan (e + f * x)) * h)
  have hn4 : c + d * I.tan (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨H4, hn2⟩, H4, hn4⟩, ⟨H1, H1⟩, ?_⟩
  generalize I.tan (e + f * x) = X1 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : c + d * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion_holds_complex : rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion.HoldsForAllExponents .complex := rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion.conditions rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion.body rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion.result rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6⟩ := hc
  have hv1 : a * c - b * d ≠ 0 := fun h => mul_ne_zero (pow_ne_zero 2 H3) H2 (by
      linear_combination (a * c + b * d) * h + d ^ 2 * hq1)
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.tan (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.tan (e + f * x)) 2 * (a + b * I.tan (e + f * x))) 1 H8
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : a * c + -1 * b * d ≠ 0 := fun h => hv1 (by linear_combination h)
  refine ⟨⟨⟨H9, hr1⟩, ⟨H9, H9, hr1⟩, H9, H10⟩, ⟨hn1, mul_ne_zero (H3) (H2)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((2 * d * I.root (a + b * I.tan (e + f * x)) 2 * (a * c ^ 2 * I.tan
      (e + f * x) + a * c * d + a * d ^ 2 * I.tan (e + f * x) - b * c * d * I.tan (e + f * x))) /
      (a * (c + d * I.tan (e + f * x)) * (a * c - b * d) * (c ^ 2 + d ^ 2))) hq1 ?_
  rw [show a * c - b * d = a * c + -1 * b * d by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : a * c + -1 * b * d = D1 at *
  generalize eD2 : c ^ 2 + d ^ 2 = D2 at *
  generalize eD3 : c + d * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion_holds_complex : rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion.HoldsForAllExponents .complex := rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, hq2, Ho1, H3⟩ := hc
  obtain rfl : m = -n - 1 := by linear_combination hq2
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n - 1) + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n - 1) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n - 1) + 1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n - 1) * (a + b * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : 2 * f * (-n - 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show 2 * f * (-n - 1) * (b * c + -1 * a * d) = 2 * (n + 1) * f * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (hn2)
  refine ⟨⟨⟨H6, hp4.1⟩, H6, H7⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, hn3⟩, mul_ne_zero (by norm_num) (hv1)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) (-n - 1) * P.pow (c + d * I.tan
      (e + f * x)) n * I.tan (e + f * x) ^ 2) / (2 * a * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : -n - 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize P.pow (a + b * X1) (-n - 1) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -n - 1 = D2 at *
  generalize eD3 : b * c + -1 * a * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.app2 .add (.var "n") (.int 1)) (.int 0), .ne (.var "f")
      (.int 0)]}

theorem rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, hq2, -, H3, H4⟩ := hc
  obtain rfl : m = -n - 1 := by linear_combination hq2
  have hv1 : b ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by
        linear_combination hq1 - 1 * b * h)]; ring)
  have hv2 : a * c - b * d ≠ 0 := fun h => (mul_ne_zero H2 (pow_ne_zero 2 hv1))
      (by linear_combination (-1) * ((a * c + b * d) * h + (-c ^ 2) * hq1))
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n - 1) + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n - 1) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : f * (-n - 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show f * (-n - 1) * (c ^ 2 + d ^ 2) = (-1) * (n + 1) * f * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H2)
  have hn2 : a * c + -1 * b * d ≠ 0 := fun h => hv2 (by linear_combination h)
  refine ⟨⟨⟨H7, H6⟩, H7, hp1.1⟩, ⟨⟨⟨⟨⟨H7, H6⟩, H7, hp1.1⟩, hn1⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) (-n - 1) * P.pow (c + d * I.tan
      (e + f * x)) n * d * (c + d * I.tan (e + f * x)) * (c * I.tan (e + f * x) + d)) /
      ((a + b * I.tan (e + f * x)) * (a * c - b * d) * (c ^ 2 + d ^ 2))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : -n - 1 ≠ 0 := fun h => H3 (by linear_combination -h)
  rw [show a * c - b * d = a * c + -1 * b * d by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize P.pow (a + b * X1) (-n - 1) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -n - 1 = D2 at *
  generalize eD3 : c ^ 2 + d ^ 2 = D3 at *
  generalize eD4 : a * c + -1 * b * d = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction with
  id := rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionNondegenerate, rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H1, hq1, H2, Hg1, Ho1, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H6, hp2.1⟩, H6⟩, ⟨⟨⟨⟨H6, H5⟩, H6, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (H1)) (H3)) (H7)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H1)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.tan (e + f * x)) n * (a * c * d * n * I.tan
      (e + f * x) ^ 2 - a * c * d - a * d ^ 2 * n * I.tan (e + f * x) - a * d ^ 2 * I.tan
      (e + f * x) - b * c ^ 2 * I.tan (e + f * x) ^ 2 + b * c * d * n * I.tan
      (e + f * x) ^ 3 - b * c * d * I.tan (e + f * x) ^ 3 - b * d ^ 2 * n * I.tan
      (e + f * x) ^ 2)) / (2 * a * (c + d * I.tan (e + f * x)) * (a + b * I.tan (e + f * x)) ^ 2 *
      (a * d - b * c))) hq1 ?_
  have hx1 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction with
  id := rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionNondegenerate, rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H1, hq1, H2, Ho1, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.tan (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.tan
      (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H6, hp3.1⟩, H6⟩, ⟨⟨⟨⟨H6, hp1.1⟩, H6, mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (hv1)) (H3)) (H7)⟩, mul_ne_zero (by norm_num) (pow_ne_zero _ (hv1))⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.tan (e + f * x)) n * (a * c + a * d * n * I.tan
      (e + f * x) + a * d * I.tan (e + f * x) + b * d * n * I.tan (e + f * x) ^ 2))) / (2 * a ^ 2 *
      (c + d * I.tan (e + f * x)) * (a + b * I.tan (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction with
  id := rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionNondegenerate, rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H1, hq1, H2, -, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H6, H5⟩, H6⟩, ⟨⟨⟨⟨H6, hp1.1⟩, H6, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (H3)) (H1)) (H7)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H1)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.tan (e + f * x)) n * I.tan (e + f * x) ^ 2 *
      (a * d * n + a * d - b * c + b * d * n * I.tan (e + f * x))) / (2 * a * (a + b * I.tan
      (e + f * x)) ^ 2 * (a * d - b * c))) hq1 ?_
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, Ho2, -, -, H3, H4⟩ := hc
  have hv1 : b ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by
        linear_combination hq1 - 1 * b * h)]; ring)
  have hv2 : a * d + b * c ≠ 0 := fun h => (mul_ne_zero H2 (pow_ne_zero 2 hv1))
      (by linear_combination (-1) * ((a * d - b * c) * h + (-d ^ 2) * hq1))
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 2) (r := P.pow (a + b * I.tan
      (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 2 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 3)⁻¹) 1 (-3) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : d * f * (b * c + a * d) * (n + 1) ≠ 0 := by
    rw [show d * f * (b * c + a * d) * (n + 1) = (n + 1) * d * f * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H3)) (H4)) (hv2)
  have hn3 : d * (b * c + a * d) * (n + 1) ≠ 0 := by
    rw [show d * (b * c + a * d) * (n + 1) = (n + 1) * d * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H3)) (hv2)
  refine ⟨⟨⟨⟨H7, hp1.1⟩, H7, hp2.1⟩, H7⟩, ⟨⟨⟨⟨⟨H7, hp1.1⟩, H7, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * I.tan (e + f * x) * (a ^ 2 * c * d * m + a ^ 2 * c * d * n - a ^ 2 * c * d +
      a ^ 2 * d ^ 2 * m * I.tan (e + f * x) - 2 * a ^ 2 * d ^ 2 * I.tan
      (e + f * x) - a * b * c ^ 2 * m + 2 * a * b * c ^ 2 - a * b * c * d * m * I.tan
      (e + f * x) + 2 * a * b * c * d * n * I.tan (e + f * x) + 4 * a * b * c * d * I.tan
      (e + f * x) + b ^ 2 * c * d * n * I.tan (e + f * x) ^ 2 + b ^ 2 * c * d * I.tan
      (e + f * x) ^ 2))) / (d * (n + 1) * (a + b * I.tan (e + f * x)) ^ 3 * (a * d + b * c))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn4 : b * c + a * d ≠ 0 := fun h => hv2 (by linear_combination h)
  have hn5 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show a * d + b * c = b * c + a * d by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : b * c + a * d = D2 at *
  generalize eD3 : n + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.var "d") (.int 0), .ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, ⟨k1, hi1⟩, Ho1, H3, -, -, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1
      (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2 + -1) (r :=
      P.pow (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.tan (e + f * x)) ^ 3)⁻¹) 1
      (-3) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H8, hp1.1⟩, H8, H9⟩, H8⟩, ⟨⟨⟨⟨⟨H8, hp1.1⟩, H8, hp2.1⟩, mul_ne_zero (mul_ne_zero (H4)
      (H5)) (H3)⟩, mul_ne_zero (H4) (H3)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H8 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.tan
      (e + f * x)) n * (a * c * I.tan (e + f * x) * (k1 : 𝕜) - 4 * a * c * I.tan
      (e + f * x) + 2 * a * d * n + 2 * a * d + b * c * I.tan (e + f * x) ^ 2 *
      (k1 : 𝕜) - 4 * b * c * I.tan (e + f * x) ^ 2 + b * c * (k1 : 𝕜) - 4 * b * c + 2 * b * d * n *
      I.tan (e + f * x) + b * d * I.tan (e + f * x) * (k1 : 𝕜) - 2 * b * d * I.tan (e + f * x))) /
      (d * (2 * n + (k1 : 𝕜) - 2) * (a + b * I.tan (e + f * x)) ^ 3)) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  rw [show 2 * n + (k1 : 𝕜) - 2 = 2 * ((k1 : 𝕜) / 2 + n + -1 * 1) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, Ho2, -, -, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.tan (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.tan
      (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : m ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * f * m ≠ 0 := by
    rw [show 2 * a * f * m = 2 * a * f * m by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H3)) (hn1)
  have hn3 : 2 * a ^ 2 * m ≠ 0 := by
    rw [show 2 * a ^ 2 * m = 2 * m * a ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ hv1)
  refine ⟨⟨⟨⟨H6, hp4.1⟩, H6, hp5.1⟩, H6⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * (a * c * m + 2 * a * d * m * I.tan (e + f * x) - a * d * n * I.tan
      (e + f * x) + a * d * I.tan (e + f * x) + b * d * m * I.tan
      (e + f * x) ^ 2 - b * d * n * I.tan (e + f * x) ^ 2 + b * d * I.tan (e + f * x) ^ 2))) /
      (2 * m * a ^ 2 * (a + b * I.tan (e + f * x)) * (c + d * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx2 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, -, -, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : 2 * f * m * (b * c + -1 * a * d) ≠ 0 := by
    rw [show 2 * f * m * (b * c + -1 * a * d) = (-2) * f * m * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)) (hn2)
  have hn4 : 2 * a * m * (b * c + -1 * a * d) ≠ 0 := by
    rw [show 2 * a * m * (b * c + -1 * a * d) = (-2) * a * m * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (hn1)) (hn2)
  refine ⟨⟨⟨⟨H6, hp4.1⟩, H6, H7⟩, H6⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, hn3⟩, hn4⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * I.tan (e + f * x) ^ 2 * (a * d * n + a * d + b * c * m + b * d * m * I.tan
      (e + f * x) + b * d * n * I.tan (e + f * x) + b * d * I.tan (e + f * x)))) / (2 * a * m *
      (a + b * I.tan (e + f * x)) * (a * d - b * c))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, H3, -, -, H4⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.tan (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.tan
      (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H7, H6⟩, H7, hp4.1⟩, H7⟩, ⟨⟨⟨⟨⟨H7, H6⟩, H7, hp1.1⟩, mul_ne_zero (H4) (H3)⟩,
      mul_ne_zero (hv1) (H3)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * d * m * I.tan (e + f * x))) / (a * (m + n - 1) * (a + b * I.tan
      (e + f * x)) * (c + d * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx2 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  rw [show m + n - 1 = m + n + -1 * 1 by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  generalize eD3 : m + n + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, -, -, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : f * (n + 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show f * (n + 1) * (c ^ 2 + d ^ 2) = (n + 1) * f * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H3)) (H2)
  have hn3 : a * (c ^ 2 + d ^ 2) * (n + 1) ≠ 0 := by
    rw [show a * (c ^ 2 + d ^ 2) * (n + 1) = (n + 1) * a * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hv1)) (H2)
  refine ⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, H6⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * d * m * I.tan (e + f * x) * (c + d * I.tan (e + f * x)))) / (a * (n + 1) *
      (a + b * I.tan (e + f * x)) * (c ^ 2 + d ^ 2))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : c ^ 2 + d ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi04_03_02_01Rule047TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule047TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule047TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule047TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int
      (-1))) (.int 0)]}

theorem rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule047TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3, ⟨k1, hi1⟩, Ho1, -, -, -, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1
      (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2 + -1) (r :=
      P.pow (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.tan (e + f * x)) ^ 3)⁻¹) 1
      (-3) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 3) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.tan (e + f * x)) ^ 3)⁻¹) 1
      (-3) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : 2 * n + (k1 : 𝕜) - 2 ≠ 0 := fun h => H8 (by linear_combination (1 / 2) * h)
  have hn2 : d * f * ((k1 : 𝕜) / 2 + n + -1 * 1) ≠ 0 := by
    rw [show d * f * ((k1 : 𝕜) / 2 + n + -1 * 1) = (1 / 2) * d * f * (2 * n + (k1 : 𝕜) - 2) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H5)) (hn1)
  have hn3 : d * ((k1 : 𝕜) / 2 + n + -1 * 1) ≠ 0 := by
    rw [show d * ((k1 : 𝕜) / 2 + n + -1 * 1) = (1 / 2) * d * (2 * n + (k1 : 𝕜) - 2) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn1)
  refine ⟨⟨⟨⟨H11, hp5.1⟩, H11, H12⟩, H11, H11⟩, ⟨⟨⟨⟨⟨H11, hp1.1⟩, H11, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H11 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H11 rfl⟩, ?_⟩
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : (k1 : 𝕜) / 2 + n + -1 * 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + n + -1 * 1 = (1 / 2) * (2 * n + (k1 : 𝕜) - 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate_holds_real : rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_02_01Rule048TwoPowersOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule048TwoPowersOfLinearInTanReduction.conditions rubi04_03_02_01Rule048TwoPowersOfLinearInTanReduction.body rubi04_03_02_01Rule048TwoPowersOfLinearInTanReduction.result rubi04_03_02_01Rule048TwoPowersOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule048TwoPowersOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule048TwoPowersOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3, Ho1, Ho2, Ho3, ⟨k1, hi1⟩, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.tan (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.tan (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.tan
      (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : f * ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) = (1 / 2) * ((k1 : 𝕜) + 2) * f *
        (a ^ 2 + b ^ 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H5)) (H2)
  have hn3 : ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) = (1 / 2) * ((k1 : 𝕜) + 2) * (a ^ 2 + b ^ 2) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)
  refine ⟨⟨⟨⟨H10, hp1.1⟩, H10, hp5.1⟩, H10, H10⟩, ⟨⟨⟨⟨⟨H10, hp1.1⟩, H10, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H10 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H10 rfl⟩, ?_⟩
  have hx1 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + 1 = D2 at *
  generalize eD3 : a ^ 2 + b ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_03_02_01Rule048TwoPowersOfLinearInTanReduction_holds_real : rubi04_03_02_01Rule048TwoPowersOfLinearInTanReduction.HoldsForAllExponents .real := rubi04_03_02_01Rule048TwoPowersOfLinearInTanReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_03_02_01Rule048TwoPowersOfLinearInTanReduction_holds_complex : rubi04_03_02_01Rule048TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := rubi04_03_02_01Rule048TwoPowersOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_03_02_01Rule050TwoPowersOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule050TwoPowersOfLinearInTanReduction.conditions rubi04_03_02_01Rule050TwoPowersOfLinearInTanReduction.body rubi04_03_02_01Rule050TwoPowersOfLinearInTanReduction.result rubi04_03_02_01Rule050TwoPowersOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule050TwoPowersOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule050TwoPowersOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3, ⟨k1, hi1⟩, Ho1, -, -, -, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.tan (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : f * ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) * (b * c + -1 * a * d) = (-1 / 2) *
        ((k1 : 𝕜) + 2) * f * (a * d - b * c) * (a ^ 2 + b ^ 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H5)) (hn2)) (H2)
  have hn4 : ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show ((k1 : 𝕜) / 2 + 1) * (a ^ 2 + b ^ 2) * (b * c + -1 * a * d) = (-1 / 2) *
        ((k1 : 𝕜) + 2) * (a * d - b * c) * (a ^ 2 + b ^ 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (H2)
  refine ⟨⟨⟨⟨H10, hp1.1⟩, H10, H11⟩, H10, H10⟩, ⟨⟨⟨⟨⟨H10, hp1.1⟩, H10, hp2.1⟩, hn3⟩, hn4⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H10 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H10 rfl⟩, ?_⟩
  have hn5 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  generalize eD2 : a ^ 2 + b ^ 2 = D2 at *
  generalize eD3 : b * c + -1 * a * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_03_02_01Rule050TwoPowersOfLinearInTanReduction_holds_real : rubi04_03_02_01Rule050TwoPowersOfLinearInTanReduction.HoldsForAllExponents .real := rubi04_03_02_01Rule050TwoPowersOfLinearInTanReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_03_02_01Rule050TwoPowersOfLinearInTanReduction_holds_complex : rubi04_03_02_01Rule050TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := rubi04_03_02_01Rule050TwoPowersOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction_holds_complex : rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction, rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction_holds_real : rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction, rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction, rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction_holds_complex : rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction, rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction_holds_real : rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction, rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction, rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction_holds_complex : rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction, rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction_holds_real : rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction, rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction, rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate_holds_real_integer_exponents
