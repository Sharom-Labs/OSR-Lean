module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules043To058WithExpansionsInTanOrCot
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules032To079WithSinOrCosOfFunctionOrReciprocal
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RuleApplicability
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Tangent

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion_applies_somewhere_complex_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.complex rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion env t := by
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "b" then 1 else if s = "c" then 1 else if s = "d" then 0 else if s = "e" then 0 else if s = "f" then 0 else if s = "A" then 1 else if s = "B" then 0 else if s = "m" then 0 else if s = "n" then 0 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with v
    norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting env t := by
  let env : String → ℝ := fun s => if s = "u" then 1 else if s = "v" then (Real.pi/2:ℝ) else if s = "w" then (Real.pi/2:ℝ) else if s = "p" then 1 else if s = "q" then 1 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · filter_upwards with v
    norm_num [rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · norm_num [rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]

theorem rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting_applies_somewhere_complex_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.complex rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting env t := by
  let env : String → ℂ := fun s => if s = "u" then 1 else if s = "v" then ((Real.pi/2:ℝ):ℂ) else if s = "w" then ((Real.pi/2:ℝ):ℂ) else if s = "p" then 1 else if s = "q" then 1 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · filter_upwards with v
    norm_num [rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · norm_num [rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]

theorem rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting env t := by
  let env : String → ℝ := fun s => if s = "u" then 1 else if s = "v" then 0 else if s = "w" then 0 else if s = "p" then 1 else if s = "q" then 1 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · filter_upwards with v
    norm_num [rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · norm_num [rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]

theorem rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting_applies_somewhere_complex_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.complex rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting env t := by
  let env : String → ℂ := fun s => if s = "u" then 1 else if s = "v" then 0 else if s = "w" then 0 else if s = "p" then 1 else if s = "q" then 1 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · filter_upwards with v
    norm_num [rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · norm_num [rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]

theorem rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting env t := by
  let env : String → ℝ := fun s => if s = "u" then 1 else if s = "v" then (Real.pi/4:ℝ) else if s = "w" then (Real.pi/4:ℝ) else if s = "p" then 1 else if s = "q" then 1 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · filter_upwards with v
    norm_num [rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · norm_num [rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]

theorem rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting_applies_somewhere_complex_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.complex rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting env t := by
  let env : String → ℂ := fun s => if s = "u" then 1 else if s = "v" then ((Real.pi/4:ℝ):ℂ) else if s = "w" then ((Real.pi/4:ℝ):ℂ) else if s = "p" then 1 else if s = "q" then 1 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · filter_upwards with v
    norm_num [rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
  · norm_num [rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,← Complex.ofReal_sin,← Complex.ofReal_cos,Real.sin_pi_div_four,Real.cos_pi_div_four]
    rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num [Real.sin_pi_div_four,Real.cos_pi_div_four]

theorem rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting env t := by
  let env : String → ℝ := fun s => if s = "u" then 1 else if s = "v" then 0 else if s = "w" then 0 else if s = "p" then 0 else if s = "q" then 0 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with v
    norm_num [rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

theorem rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting env t := by
  let env : String → ℝ := fun s => if s = "u" then 1 else if s = "v" then Real.pi/2 else if s = "w" then 0 else if s = "p" then 0 else if s = "q" then 0 else if s = "m" then 1 else if s = "n" then -1 else if s = "a" then 1 else if s = "b" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with v
    norm_num [rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting,rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion,Toolkit.conditionBCPlusADNonzero,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,RealFunctions.sec,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction.conditions rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction.body rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction.result rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity)
  · simp only [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (((env "B" * ((env "b" * env "c") + (env "a" * env "d"))) + (env "A" * ((env "a" * env "c") + ((-1 : ℝ) * env "b" * env "d")))) * ((((env "a" ^ 2) + (env "b" ^ 2)) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)).add (hΦ1.const_mul (env "b" * ((env "A" * env "b") + ((-1 : ℝ) * env "a" * env "B")) * ((((env "b" * env "c") + ((-1 : ℝ) * env "a" * env "d")) * ((env "a" ^ 2) + (env "b" ^ 2))))⁻¹))).add (hΦ2.const_mul (env "d" * ((env "B" * env "c") + ((-1 : ℝ) * env "A" * env "d")) * ((((env "b" * env "c") + ((-1 : ℝ) * env "a" * env "d")) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals ring1
    · simp [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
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

theorem rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction.conditions rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction.body rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction.result rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity)
  · simp only [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (((env "B" * ((env "b" * env "c") + (env "a" * env "d"))) + (env "A" * ((env "a" * env "c") + ((-1 : ℂ) * env "b" * env "d")))) * ((((env "a" ^ 2) + (env "b" ^ 2)) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)).add (hΦ1.const_mul (env "b" * ((env "A" * env "b") + ((-1 : ℂ) * env "a" * env "B")) * ((((env "b" * env "c") + ((-1 : ℂ) * env "a" * env "d")) * ((env "a" ^ 2) + (env "b" ^ 2))))⁻¹))).add (hΦ2.const_mul (env "d" * ((env "B" * env "c") + ((-1 : ℂ) * env "A" * env "d")) * ((((env "b" * env "c") + ((-1 : ℂ) * env "a" * env "d")) * ((env "c" ^ 2) + (env "d" ^ 2))))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals ring1
    · simp [rubi04_03_03_01Rule025LinearInTanOverTwoFactorsOfLinearInTanReduction, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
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

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction.conditions rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction.body rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction.result rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, H2, H3, Ho1, -, -, -, -, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) = (-1) * (m + 1) * f *
        (a * d - b * c) * (a ^ 2 + b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H5)) (hn2)) (H2)
  have hn4 : (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + b ^ 2) = (-1) * (m + 1) * (a * d - b * c) *
        (a ^ 2 + b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (H2)
  refine ⟨⟨⟨⟨H13, hp1.1⟩, H13, H12⟩, H13, H13⟩, ⟨⟨⟨⟨⟨H13, hp1.1⟩, H13, hp2.1⟩, hn3⟩, hn4⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H13 rfl⟩, ?_⟩
  have hn5 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : a ^ 2 + b ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_real : rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .real := rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_complex : rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_03_01Rule023TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction.conditions rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction.body rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction.result rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, H2, H3, Hg1, Ho1, Hg2, Ho2, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + n ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Hg1 Hg2
      (by push_cast; linear_combination h)
  have hn2 : f * (m + n) ≠ 0 := by
    rw [show f * (m + n) = f * (m + n) by ring]
    exact mul_ne_zero (H5) (hn1)
  have hn3 : m + n ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨H14, hp3.1⟩, H14, hp4.1⟩, H14, H14⟩, ⟨⟨⟨⟨⟨H14, H11⟩, H14, H13⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H14 rfl⟩, ?_⟩
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  generalize eD3 : m + n = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_real : rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .real := rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_complex : rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_03_01Rule024TwoPowersOfLinearInTanTimesLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
