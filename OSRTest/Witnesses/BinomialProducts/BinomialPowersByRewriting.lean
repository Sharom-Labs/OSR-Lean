module

public import OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting
public import OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRules009To013OfFunctionByRewriting
public import OSR.Toolkit.RuleApplicability
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Checks of rules (binomial products, section 1.1.1.1): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting := by
  let sample := fun s:String => if s="a" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting := Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting := Rubi.rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting := by
  let sample := fun s:String => if s="b" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting := Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting := Rubi.rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting := by
  let sample := fun s:String => if s="a" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting := by
  let sample := fun s:String => if s="b" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting := by
  let sample := fun s:String => if s="c" ∨ s="j" ∨ s="n" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting := Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting := Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate,Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate,Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate,Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate := Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate := Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting := by
  let sample := fun s:String => if s="d" ∨ s="mm" then -1 else if s="c" then 4 else if s="a" ∨ s="n2" then 2 else (1:K)
  have near : ∀ᶠ z in 𝓝 (1:K), 2+z≠0 :=
    (show ContinuousAt (fun z:K => 2+z) 1 by fun_prop).eventually_ne (by norm_num)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards [near] with z hz
    projectNum [Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some,hz] 
  · projectNum [Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting := Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting := Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate := by
  let sample := fun s:String => if s="d" ∨ s="mm" then -1 else if s="c" then 4 else if s="a" then 2 else if s="b" then 1 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate := Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate := Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

end OSR.Toolkit
