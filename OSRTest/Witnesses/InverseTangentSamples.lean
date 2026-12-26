module

public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
public import OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules067To088WithExpOfArccoth
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules001To012OfArctanhOrArccothOfBinomialPowerOrLinearInExp
public import OSR.Toolkit.RuleApplicability
import OSR.Rubi.Chapter05.Section05_03_06.ProofsRules007To013OfExpOfArctan
import OSR.Toolkit.IntegerLiterals
import OSRTest.Witnesses.SampleValues

@[expose] public section
noncomputable section

/-! Points where the rules with inverse tangent, cotangent, and their hyperbolic forms apply. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem arccot_and_arccoth_exp_and_power_rules_apply (r : CalculusRule) (hr : r=Rubi.rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting ∨ r=Rubi.rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting ∨ r=Rubi.rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting ∨ r=Rubi.rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting) :
    RuleAppliesAtOneWithNonzeroIntegrand .real r := by
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using intValue_real_intCast (-1)
  have zero : intValue? (0:ℝ)=some 0 := by simpa using intValue_real_intCast 0
  rcases hr with h|h|h|h <;> subst r <;> refine ⟨sampleWithCEqTwoAndAEqUEqOne, ?_, ?_, ?_⟩ <;>
    first | (filter_upwards with z; norm_num [Rubi.rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting,Rubi.rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting,Rubi.rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting,Rubi.rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting,Defined,eval,sampleWithCEqTwoAndAEqUEqOne,FieldInterpretation.real,neg,zero])
          | norm_num [Rubi.rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting,Rubi.rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting,Rubi.rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting,Rubi.rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting,Defined,eval,sampleWithCEqTwoAndAEqUEqOne,FieldInterpretation.real,neg,zero]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem exp_arctan_and_arctanh_rules_apply (r : CalculusRule)
    (hr : r=Rubi.rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting ∨ r=Rubi.rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate ∨ r=Rubi.rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting) : RuleAppliesAtOneWithNonzeroIntegrand .real r := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using (intValue?_eq_some_iff (2:ℝ) 2).2 (by norm_num)
  have one : intValue? (1:ℝ)=some 1 := (intValue?_eq_some_iff ..).2 (by norm_num)
  have neg : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff ..).2 (by norm_num)
  refine ⟨Rubi.Section05_03_06.sampleWithGivenD 1,?_,?_,?_⟩
  · rcases hr with h|h|h <;> subst r <;> projectNum [Rubi.rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting,Rubi.rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate,Rubi.rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting,Rubi.rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting,Rubi.Section05_03_06.sampleWithGivenD,Defined,Condition.Holds,eval,FieldInterpretation.real,two,one]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    rcases hr with h|h|h <;> subst r <;> projectNum [Rubi.rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting,Rubi.rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate,Rubi.rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting,Rubi.rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting,Rubi.Section05_03_06.sampleWithGivenD,Defined,eval,FieldInterpretation.real,neg,two,one,hv]
  · rcases hr with h|h|h <;> subst r <;> projectNum [Rubi.rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting,Rubi.rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate,Rubi.rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting,Rubi.rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting,Rubi.Section05_03_06.sampleWithGivenD,Defined,eval,FieldInterpretation.real,neg,two,one]

end

end OSR.Toolkit
