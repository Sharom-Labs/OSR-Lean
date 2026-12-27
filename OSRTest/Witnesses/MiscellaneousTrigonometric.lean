module

public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules049To050WithPowersOfCosOrSinOfQuotientOfLinearByLinearBySubstitution
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX
public import OSRTest.Witnesses.Applies
public import OSRTest.Witnesses.SampleValues
import OSR.FractionalPower.Semantics
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! Checks of rules (miscellaneous trigonometric): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unusedSimpArgs false

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one
open OSR OSR.Calculus Filter Topology

theorem _root_.OSR.Rubi.rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting_applies_somewhere_complex_with_nonzero_integrand : ∃ env t, RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting env t := by
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "b" then 1 else if s = "v" then 0 else if s = "n" then 1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [Rubi.rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,Rubi.rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [Rubi.rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,Rubi.rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [Rubi.rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,Rubi.rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting,env,Condition.Holds,Defined,eval,FieldInterpretation.complex,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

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

theorem _root_.OSR.Rubi.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate,Rubi.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate, Rubi.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℝ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    sampleDomain [Rubi.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate, Rubi.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment : String → ℝ
  | "a" => 0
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

theorem _root_.OSR.Rubi.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate _root_.OSR.Rubi.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate,Rubi.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate, Rubi.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℝ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    sampleDomain [Rubi.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate, Rubi.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi04_07_09Rule050PowerOfCosOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

end OSR.Toolkit
