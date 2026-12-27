module

public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
public import OSR.Toolkit.BinomialRuleCopies
public import OSR.Toolkit.RuleApplicability
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Checks of rules (binomial products, sections 1.1.3 and 1.1.4): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section

open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy_not_holds_real_integer_exponents : ¬ Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy.conditions Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy.body Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy.result Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "b" then 1 else 0) (0 : ℝ) (by simp [Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_neg_four, intValue_neg_five, intValue_neg_six, intValue_neg_seven, intValue_neg_eight, intValue_neg_nine, intValue_neg_ten, intValue_neg_eleven, intValue_neg_twelve, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (Eventually.of_forall fun w => by simp [Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_neg_four, intValue_neg_five, intValue_neg_six, intValue_neg_seven, intValue_neg_eight, intValue_neg_nine, intValue_neg_ten, intValue_neg_eleven, intValue_neg_twelve, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | (exact ⟨2, by rw [one_add_one_eq_two]; exact intValue_two, by norm_num⟩) | (norm_num <;> first | exact ⟨_, intValue_neg_six⟩ | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℂ) + 1 = 2 by norm_num]; exact intValue_two) | (refine ⟨2, ?_, by norm_num⟩; rw [show (1:ℝ) + 1 = 2 by norm_num]; exact intValue_two) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2)) | (intro h; have h2 := congrArg Complex.exp h; rw [Complex.exp_log (by norm_num), Complex.exp_zero] at h2; norm_num at h2))
    (fun h w => w * (((Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "b" then 1 else 0) "x" (0 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_01_04_01Rule011OneOverSqrtOfXPowerSumReductionCopy, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_neg_four, intValue_neg_five, intValue_neg_six, intValue_neg_seven, intValue_neg_eight, intValue_neg_nine, intValue_neg_ten, intValue_neg_eleven, intValue_neg_twelve, intValue_ofNat, intValue_neg_ofNat, assignmentWithIntegralValues] at h <;> norm_num at h

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem _root_.OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion.result) :
    env "b" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting := by
  let sample := fun s:String => if s="f1" ∨ s="f2" ∨ s="m" ∨ s="n" ∨ s="n2" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting := Rubi.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion := by
  let sample := fun s:String => if s="b" ∨ s="m" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion := Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion := Rubi.rubi01_01_03_04Rule070XPowerOverTwoBinomialsExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

end

end OSR.Toolkit
