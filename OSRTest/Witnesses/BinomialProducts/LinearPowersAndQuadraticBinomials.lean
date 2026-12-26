module

public import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRules001To003OfLinear
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules017To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules038To067WithPowersOfLinear
public import OSR.Toolkit.RuleApplicability
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Checks of rules (binomial products, section 1.1.2.7): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section

open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded_not_holds_real_integer_exponents : ¬ Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.conditions Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.body Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.result Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) (1 : ℝ) (by simp [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (Eventually.of_forall fun w => by simp [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (fun h w => w * (((Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat, intValue_neg_six, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded_not_holds_complex_integer_exponents : ¬ Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.conditions Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.body Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.result Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) (1 : ℂ) (by simp [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (Eventually.of_forall fun w => by simp [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat] <;> first | positivity | norm_num [intValue_two, intValue_neg_six, exists_intValue_two_nonneg, exists_intValue_neg_six, exists_intValue_neg_one, exists_intValue_neg_four])
    (fun h w => w * (((Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "p" then -3 else if s = "a" ∨ s = "m" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi01_01_02_07Rule017LinearPowerTimesQuadraticBinomialPowerReductionSuperseded, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, intValue_ofNat, intValue_neg_ofNat, intValue_neg_six, assignmentWithIntegralValues] at h <;> norm_num at h

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion := by
  let sample := fun s:String => if s="c" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    have h0 : ContinuousAt (fun z:K => 2+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 2+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
    all_goals tauto
  · norm_num [Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion := Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion := Rubi.rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting := by
  let sample := fun s:String => if s="b" then -1 else if s="a" then 4 else if s="c" then 2 else (1:K)
  have near : ∀ᶠ z in 𝓝 (1:K), 4+-z^2≠0 :=
    (show ContinuousAt (fun z:K => 4+-z^2) 1 by fun_prop).eventually_ne (by norm_num)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards [near] with z hz
    projectNum [Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some,hz] 
  · projectNum [Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting := Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting := Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate := by
  let sample := fun s:String => if s="b" ∨ s="d" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate,Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate := Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate := Rubi.rubi01_01_02_07Rule001LinearOverQuadraticBinomialRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

end OSR.Toolkit
