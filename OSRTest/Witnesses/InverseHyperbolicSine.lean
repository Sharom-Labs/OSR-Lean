module

public import OSR.Rubi.Chapter07.Section07_01_02.ProofsRule005XPowerTimesPowerOfLinearInArcsinhReduction
public import OSR.Rubi.Chapter07.Section07_01_04.ProofsRule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction
public import OSR.Rubi.Chapter07.Section07_01_04.ProofsRules024To025OfXPowerAndQuadraticBinomialPowerAndPowerOfLinearInArcsinh
public import OSR.Toolkit.InverseHyperbolicSamples
public import OSR.Toolkit.RuleApplicability
public import OSR.Toolkit.SampleValues
public import OSRTest.Witnesses.SampleValues
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.Rubi.Chapter07.Section07_01_04.RuleLemmas
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! Checks of rules (inverse hyperbolic sine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unusedSimpArgs false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem p_positive_integer_of_arcsinh_over_x_conditions (env:String→ℝ) (gs:∀ g∈Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.conditions,g.Holds .real env)
    (t:ℝ) (_h:Defined FieldInterpretation.real (Function.update env "x" t) Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.body) :
    ∃ p:ℤ, 0<p ∧ env "p"=(p:ℝ) := by
  have g1:=gs _ (show Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.conditions[1]! ∈ Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.conditions by simp [Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction])
  have g2:=gs _ (show Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.conditions[2]! ∈ Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.conditions by simp [Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction])
  norm_num [Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g1 g2
  obtain ⟨p,hp⟩:=g1
  have ep := (intValue?_eq_some_iff _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by linarith),ep⟩

theorem arcsinh_mul_quadratic_pow_div_x_applies_somewhere_real : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined FieldInterpretation.real (Function.update ρ "x" u) Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.body) ∧
    eval FieldInterpretation.real (Function.update ρ "x" t) Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.body≠0 := ⟨_,(1/2),arcsinh_over_x_reduction_nonvacuous_at_sample⟩

theorem arcsinh_mul_quadratic_pow_div_x_not_holds_with_extra_conditions (extra : List Condition) (env:String→ℝ) (t:ℝ)
    (gs:∀ g∈Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.conditions++extra,g.Holds .real env)
    (source:∀ᶠ u in 𝓝 t,Defined FieldInterpretation.real (Function.update env "x" u) Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.body) :
    ¬ ({Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction with conditions:=Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.conditions++extra} : CalculusRule).Holds .real := by
  intro valid
  have h := (valid env gs t source).1 _ (show Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.integrals[0]!∈Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction.integrals by simp [Rubi.rubi07_01_04Rule005QuadraticBinomialPowerTimesLinearInArcsinhOverXReduction])
  exact false_of_arcsinh_log_weight_residual_defined env (fun g hg=>gs g (List.mem_append_left _ hg)) t h.self_of_nhds

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem m_and_n_integers_of_arcsinh_sqrt_rule_conditions (env:String→ℝ) (_gs:∀ g∈Rubi.rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined FieldInterpretation.real (Function.update env "x" t) Rubi.rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [Rubi.rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq_some_iff _ _).1 hj⟩,⟨k,(intValue?_eq_some_iff _ _).1 hk⟩⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem arcsinh_power_times_sqrt_rule_applies_at_half :
    (∀ g∈Rubi.rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleWithMNegativeTwo true false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleWithMNegativeTwo true false) "x" u) Rubi.rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleWithMNegativeTwo true false) "x" (1/2)) Rubi.rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleWithMNegativeTwo]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [Rubi.rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleWithMNegativeTwo,lo.ne',hi.le,a1,l,sq_nonneg] ; positivity
  · have av:0<1+Real.arsinh (1/2) := by linarith [Real.arsinh_nonneg_iff.mpr (by norm_num : (0:ℝ)≤1/2)]
    norm_num [Rubi.rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleWithMNegativeTwo,av.ne']

end

section
open OSR OSR.Calculus Filter Topology

theorem arcsinh_weighted_root_applies_somewhere_real : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined FieldInterpretation.real (Function.update ρ "x" u) Rubi.rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.body) ∧
    eval FieldInterpretation.real (Function.update ρ "x" t) Rubi.rubi07_01_04Rule009XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.body≠0 := ⟨_,(1/2),arcsinh_power_times_sqrt_rule_applies_at_half⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_three
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "atSample" simpArgs (location)? : tactic
macro_rules
  | `(tactic| atSample [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate (Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.sharedSampleAssignment (2) (-3)) (2) := by
  constructor
  · intro h hh
    simp only [Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> atSample [Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.sharedSampleAssignment]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have hA := Real.arsinh_nonneg_iff.mpr (show 0 ≤ w by linarith)
    atSample [Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.sharedSampleAssignment]
    positivity

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_applies_somewhere_real : Rubi.Section07_01_04.RealRuleAppliesAtTwo Rubi.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate (Rubi.Section07_01_04.inverseHyperbolicSampleAssignment (2) (1) (1)) := by
  constructor
  · intro c hc
    simp only [Rubi.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.Section07_01_04.inverseHyperbolicSampleAssignment]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [Rubi.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.Section07_01_04.inverseHyperbolicSampleAssignment]
    all_goals sampleBounds

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_four
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]

end

end OSR.Toolkit
