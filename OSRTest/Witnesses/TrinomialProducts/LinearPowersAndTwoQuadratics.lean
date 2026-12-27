module

public import OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules001To031
public import OSR.Rubi.Chapter01.Section01_02_01_04.ProofsRules032To041
public import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRules001To004OfLinearPowerByRewriting
public import OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansion
public import OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.ProofsVersion4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansion
public import OSR.Toolkit.RuleApplicability
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.QuadraticRadicands

@[expose] public section
noncomputable section

/-! # Checks of rules (trinomial products, sections 1.2.1.4 to 1.2.1.7): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.conditions Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.body Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.result Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.integrals
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.integrals[0]!).2) ((Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "f") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc1
  have hc2 := hcs (.ne (.var "f") (.int 0)) (by simp [Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, FieldInterpretation.real] at h0
  have hp : 0 < env "a" + env "b" * t + env "c" * t ^ 2 := by
    apply quadratic_radicand_pos (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, FieldInterpretation.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, IsDifferentiable, DerivativeLaws.real, Expr.varList, Defined, eval, FieldInterpretation.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.conditions Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.body Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.result Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.integrals
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.integrals[0]!).2) ((Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.integrals[1]!).2) (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "f") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc0
  have hc1 := hcs (.ne (.var "f") (.int 0)) (by simp [Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  have h0 := hF.self_of_nhds
  simp [Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, FieldInterpretation.real] at h0
  have hp : 0 < env "a" + env "b" * t + env "c" * t ^ 2 := by
    apply quadratic_radicand_pos (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, FieldInterpretation.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, IsDifferentiable, DerivativeLaws.real, Expr.varList, Defined, eval, FieldInterpretation.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem _root_.OSR.Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.conditions Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.body Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.result Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[0]!).2) ((Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, FieldInterpretation.real] at h0
  repeat' casesm* _ ∧ _
  have hp2 : 0 < env "d" + env "e" * t + env "f" * t^2 := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.rubi01_02_01_07Version4_16Rule027QuadraticOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, IsDifferentiable, DerivativeLaws.real, Expr.varList, Defined, eval, FieldInterpretation.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem _root_.OSR.Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_real_integer_exponents_second_proof : Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.conditions Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.body Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.result Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[0]!).2) ((Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.var "C") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc1
  have hc2 := hcs (.ne (.var "c") (.int 0)) (by simp [Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, FieldInterpretation.real] at h0
  repeat' casesm* _ ∧ _
  have hp2 : 0 < env "d" + env "e" * t + env "f" * t^2 := by grind
  have hs2 := (Real.sqrt_pos.mpr hp2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Rubi.rubi01_02_01_07Version4_16Rule028QuadraticBinomialOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, IsDifferentiable, DerivativeLaws.real, Expr.varList, Defined, eval, FieldInterpretation.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting := Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting := Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate,Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate,Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate,Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate := Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate := Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting := Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting := Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate,Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate,Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate,Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate := Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate := Rubi.rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting := Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting := Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate := by
  let sample := fun s:String => if s="b" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate,Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate,Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate,Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate := Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate := Rubi.rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

end OSR.Toolkit
