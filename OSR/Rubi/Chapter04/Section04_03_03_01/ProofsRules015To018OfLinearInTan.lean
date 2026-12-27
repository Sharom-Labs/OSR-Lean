module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion_holds_complex_integer_exponents : rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.Holds .complex := by
  intro env gs t source
  have g0 := gs _ (show rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.conditions[0]! ∈ rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.conditions by simp [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,Condition.Holds] at g0
  have g1 := gs _ (show rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.conditions[1]! ∈ rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.conditions by simp [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,Condition.Holds] at g1
  have g2 := gs _ (show rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.conditions[2]! ∈ rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.conditions by simp [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
  norm_num [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,Condition.Holds] at g2
  have nz : env "b" ≠ 0 := by
    intro q
    rw [q] at g1
    have ha : env "a"=0 := by simpa using g1
    simp [q,ha] at g0
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hn] at H
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;> norm_num [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm,hn] at hv ⊢ <;> tauto
  · filter_upwards with v
    norm_num [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm,hn]
    exact nz
  · have s1 := slopes _ (show rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.integrals[0]! ∈ rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.integrals by simp [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
    have s2 := slopes _ (show rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.integrals[1]! ∈ rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.integrals by simp [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion])
    norm_num [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm,hn,-mul_inv_rev] at s1 s2 ⊢
    have d := (s1.const_mul ((env "A"*env "b"+env "a"*env "B")*(env "b")⁻¹)).add ((s2.const_mul ((env "B")*(env "b")⁻¹)).neg)
    convert d using 1
    all_goals
      have h := source.self_of_nhds
      norm_num [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm,hn] at h
      field_simp
      ring_nf at *

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion_applies_somewhere_complex_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.complex rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion env t := by
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 0 else if s = "e" then 0 else if s = "f" then 0 else if s = "A" then 1 else if s = "B" then 0 else if s = "m" then 0 else if s = "n" then 0 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with v
    norm_num [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate : CalculusRule := { rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction with id := rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.id ++ "Nondegenerate",conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)), (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)), (.gt (.int (-1)) (.var "n"))] ++ [(.ne (.var "d") (.int 0)), (.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  have ixn5 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.conditions[0]! ∈ rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction])
  norm_num [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,ixn5,Condition.Holds] at g0
  have g1 := gs _ (show rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.conditions[1]! ∈ rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction])
  norm_num [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,ixn5,Condition.Holds] at g1
  have g2 := gs _ (show rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.conditions[2]! ∈ rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction])
  norm_num [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,ixn5,Condition.Holds] at g2
  have g3 := gs _ (show rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.conditions[3]! ∈ rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction])
  norm_num [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,ixn5,Condition.Holds] at g3
  have boundn : n < -1 := by rw [en] at g3;exact_mod_cast g3
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hd
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hz : env "n"+1 ≠ 0 := by linarith
  have H := source.self_of_nhds
  norm_num [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,ixn5] at H
  have hc : Real.cos (env "e"+env "f"*t) ≠ 0 := by tauto
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    norm_num [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,ixn5] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    norm_num [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,ixn5] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.integrals[0]! ∈ rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals by simp [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate])
    norm_num [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,ixn5,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have tanD : HasDerivAt (fun z:ℝ=>Real.tan (env "e"+env "f"*z)) ((1+(Real.tan (env "e"+env "f"*t))^2)*env "f") t := by
      apply ((Real.hasDerivAt_tan hc).comp t phase).congr_deriv
      congr 1
      exact (div_eq_iff (pow_ne_zero 2 hc)).2 (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    have binn := (tanD.const_mul (env "d")).const_add (env "c")
    have pown := Toolkit.hasDerivAt_zpow_succ binn n (fun h => by dsimp; grind)
    rw [show n+1=(n+(1)) by omega] at pown
    have D := (((pown.const_mul ((-1:ℝ)*(((env "B")*(env "c"))+((-1:ℝ)*(env "A")*(env "d")))*((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))^2)))).mul_const (((env "f")*((env "d")^2)*((env "n")+(1:ℝ))*(((env "c")^2)+((env "d")^2)))⁻¹)).add ((slope.const_mul ((1:ℝ)*(((env "d")*(((env "c")^2)+((env "d")^2)))⁻¹))))
    convert D using 1
    · funext z; dsimp [Function.comp]; ring
    ·
      have stn4 := Toolkit.zpow_succ_eq_mul (env "c"+env "d"*(Real.tan (env "e"+env "f"*t))) n (fun h => by grind)
      simp only [stn4]
      generalize (env "c"+env "d"*(Real.tan (env "e"+env "f"*t)))^n = Vn
      rw [←en]
      field_simp [*]
      ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_03_01Rule004PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_03_01Rule019TwoPowersOfLinearInTanTimesLinearInTanReductionListCopy
  _root_.OSR.Rubi.rubi04_03_03_01Rule005PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion
  _root_.OSR.Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.3.1 #15: splitting into two integrals. -/
theorem rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.conditions rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.body
      rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.result rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : A * b + a * B = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn1 hn2 hg1 hb20 hb40
  grind

theorem rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion_holds_complex : rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

/-- 4.3.3.1 #18: raising `n` by 1. -/
theorem rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions
      rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body
      rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate.result rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, hn3, hl1, hn4, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : c + d * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz2
  clear hn1 hn2 hn3 hn4 hn5 hg1 hg2 hb20 hl1
  grind

theorem rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_real : rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_off_all_cuts : rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex : rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution.x rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution.conditions rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution.body rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution.result
      rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution.integrals rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 7) rfl))
    have h0A : env "A" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 9) rfl))
    have he : env "A" ^ 2 + env "B" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 5) rfl)).2.2
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.pow_int (z := 2) K (.var (m := "A") (by decide) (by
      decide)) h0A (.int 2) (by
          push_cast
          ring))
      (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hq0 := (TrigPair.tan (P := P) A).square u hcos
    have hr1 : (env "A" + env "B" * I.tan u) * (env "A" - env "B" * I.tan u) = env "A" ^ 2 * I.cos
      u ^ (-2 : ℤ) := by
      linear_combination -I.tan u ^ 2 * he + env "A" ^ 2 * hq0
    have hr0 : (env "A" + env "B" * I.tan u) ≠ 0 :=
      left_ne_zero_of_mul (hr1 ▸ mul_ne_zero (pow_ne_zero 2 h0A) (zpow_ne_zero _ hcos))
    refine ⟨hcos, hcos, (env "A" + env "B" * I.tan u), (env "A"), 1, hr0, h0A, one_ne_zero, by rw
      [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.tan u) (I.tan u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.tan u) "x" = I.tan u := (Function.update_self
      ..).trans (one_mul _)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (env "A" + ((((-1 : ℤ) : 𝕜) * env "B") * (1 * I.tan u))) = N.monomial (-1) 2 (-2) 0 :=
      N.mon_of_mul ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat]
          linear_combination -I.tan u ^ 2 * he)
      hq
    have g2 : (env "A" + (env "B" * I.tan u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg2 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "A") (.app2 .mul (.var "B")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "A" + (env "B" * I.tan w))) hφ).trans g2
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_monomial_right vg2 (.of_equalValues (.app2 _ (.pow (.app2 _ (S.var (by
      decide)) (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans hy.symm)))) (S.var (by decide)) (by
      decide)) (.pow (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans
      hy.symm)))) (S.var (by decide)) (by decide))))) (.pow K ⟨⟨trivial, ⟨⟨trivial, trivial⟩,
      trivial⟩⟩, g1⟩ (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction_holds_complex : rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction, rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction_holds_real : rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction, rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction_holds_real_integer_exponents : rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction, rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_real_integer_exponents
