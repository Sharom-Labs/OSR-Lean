module

public import OSR.Rubi.Chapter04.Section04_01_05.ProofsRules004To005WithLinearInCosAndSin
public import OSR.Rubi.Chapter04.Section04_01_05.ProofsRules017To018OfPowerOfLinearInCosAndSinBySubstitution
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules001To037
public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules003To022
public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules029To034OfXPowerBySubstitution
public import OSRTest.Witnesses.Applies
public import OSRTest.Witnesses.SampleValues
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Checks of rules (sine, sections 4.1.5, 4.1.10, and 4.1.12): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_applies_somewhere_real : ∃ (env : String → ℝ) (t : ℝ), RuleAppliesAt .real Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion env t := by
  let env : String → ℝ := fun _ => 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, Condition.Holds, Defined, eval, env, FieldInterpretation.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, Defined, eval, env, FieldInterpretation.real, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion_applies_somewhere_complex : ∃ (env : String → ℂ) (t : ℂ), RuleAppliesAt .complex Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion env t := by
  let env : String → ℂ := fun _ => 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, Condition.Holds, Defined, eval, env, FieldInterpretation.complex]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.rubi04_01_10Rule014LinearPowerTimesSinSquaredExpansion, Defined, eval, env, FieldInterpretation.complex, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

end

section
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond_not_holds_real_integer_exponents : ¬ Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.conditions Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.body Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.result Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond_not_holds_complex_integer_exponents : ¬ Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.conditions Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.body Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.result Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy_not_holds_real_integer_exponents : ¬ Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.conditions Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.body Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.result Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, Defined, eval, FieldInterpretation.real, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

theorem _root_.OSR.Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy_not_holds_complex_integer_exponents : ¬ Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.conditions Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.body Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.result Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three] <;> first | positivity | norm_num)
    (fun h w => w * (((Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "n" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [Rubi.rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy, Defined, eval, FieldInterpretation.complex, intValue_zero, intValue_one, intValue_two, intValue_three, intValue_four, intValue_neg_one, intValue_neg_two, intValue_neg_three, assignmentWithIntegralValues] at h <;> norm_num at h

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting_applies_somewhere_real_with_nonzero_integrand : ∃ env t, RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting env t := by
  let env : String → ℝ := fun s => if s = "c" then 0 else if s = "n" then -1 else 1
  have near : ∀ᶠ z in 𝓝 (0 : ℝ), Real.cos z + Real.sin z ≠ 0 :=
    (show ContinuousAt (fun z => Real.cos z + Real.sin z) 0 by fun_prop).eventually_ne (by simp)
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,env,Condition.Holds,Defined,eval,FieldInterpretation.real]
  · filter_upwards [near] with z h
    norm_num [Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,env,Defined,eval,FieldInterpretation.real,h]
  · norm_num [Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,env,eval,FieldInterpretation.real]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting_applies_somewhere_complex_with_nonzero_integrand : ∃ env t, RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting env t := by
  let env : String → ℂ := fun s => if s = "c" then 0 else if s = "n" then -1 else 1
  have near : ∀ᶠ z in 𝓝 (0 : ℂ), Complex.cos z + Complex.sin z ≠ 0 :=
    (show ContinuousAt (fun z => Complex.cos z + Complex.sin z) 0 by fun_prop).eventually_ne (by simp)
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,env,Condition.Holds,Defined,eval,FieldInterpretation.complex]
  · filter_upwards [near] with z h
    norm_num [Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,env,Defined,eval,FieldInterpretation.complex,h]
  · norm_num [Rubi.rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,env,eval,FieldInterpretation.complex]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.sampleAssignmentInWitnessesSampleValues 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate,Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.sampleAssignmentInWitnessesSampleValues, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · sampleDomain [Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.sampleAssignmentInWitnessesSampleValues, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.sampleAssignment : String → ℂ
  | "m" => 0
  | "n" => 2
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_applies_somewhere_complex : RuleAppliesAtInItsVariable FieldInterpretation.complex Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate,Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · sampleDomain [Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignmentInWitnessesSine : String → ℝ
  | "m" => 0
  | "n" => 2
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignmentInWitnessesSine 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate,Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignmentInWitnessesSine, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · sampleDomain [Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignmentInWitnessesSine, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignment : String → ℂ
  | "m" => 0
  | "n" => 2
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_applies_somewhere_complex : RuleAppliesAtInItsVariable FieldInterpretation.complex Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate,Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · sampleDomain [Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignmentInWitnessesSine : String → ℝ
  | "a" => 1
  | "b" => 0
  | "c" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignmentInWitnessesSine 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate,Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignmentInWitnessesSine, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignmentInWitnessesSine, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignment : String → ℂ
  | "a" => 1
  | "b" => 0
  | "c" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate_applies_somewhere_complex : RuleAppliesAtInItsVariable FieldInterpretation.complex Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℂ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate,Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have h := Complex.continuous_cos.continuousAt.eventually_ne (by simp : Complex.cos (0:ℂ)≠0)
    sampleDomain [Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment : String → ℝ
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate,Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · sampleDomain [Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment : String → ℝ
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate,Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · sampleDomain [Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment : String → ℝ
  | "m" => 0
  | "n" => 0
  | "c" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate _root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy, Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate, _root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have h := Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos (0:ℝ)≠0)
    sampleDomain [Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy, Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate, _root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment : String → ℝ
  | "m" => 0
  | "n" => 0
  | "c" => Real.pi/2
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate _root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy, Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate, _root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have h : ∀ᶠ w in 𝓝 (0:ℝ), Real.sin (Real.pi/2+w) ≠ 0 :=
      (Real.continuous_sin.continuousAt.comp (continuousAt_const.add continuousAt_id)).eventually_ne (by simp)
    sampleDomain [Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy, Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate, _root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy_applies_somewhere_real :
    RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy _root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment 0 := by
  refine ⟨Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate_applies_somewhere_real.1, ?_⟩
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  sampleDomain [Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,Defined,eval,FieldInterpretation.real,_root_.OSR.Rubi.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment,iz]

theorem _root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy_applies_somewhere_real :
    RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy _root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment 0 := by
  refine ⟨Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate_applies_somewhere_real.1, ?_⟩
  have iz : intValue? (0:ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  sampleDomain [Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,Defined,eval,FieldInterpretation.real,_root_.OSR.Rubi.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.sharedSampleAssignment,iz]

end

end OSR.Toolkit
