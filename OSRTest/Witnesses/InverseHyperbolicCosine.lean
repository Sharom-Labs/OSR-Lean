module

public import OSR.Rubi.Chapter07.Section07_02_02.ProofsRule005WithXPower
public import OSR.Rubi.Chapter07.Section07_02_03.ProofsRules001To025OfPowerOfLinearInArccosh
public import OSR.Rubi.Chapter07.Section07_02_04.ProofsRules045To055OfXPowerAndPowerOfLinearInArccosh
public import OSR.Rubi.Chapter07.Section07_02_06.ProofsRules001To018BySubstitution
public import OSR.Toolkit.InverseHyperbolicSamples
public import OSR.Toolkit.RuleApplicability
public import OSR.Toolkit.SampleValues
public import OSRTest.Witnesses.SampleValues
import OSR.Rubi.Chapter07.Section07_02_04.RuleLemmas
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! Checks of rules (inverse hyperbolic cosine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unusedSimpArgs false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem p_positive_integer_of_arccosh_over_x_conditions (env:String→ℝ) (gs:∀ g∈Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions,g.Holds .real env)
    (t:ℝ) (_h:Defined FieldInterpretation.real (Function.update env "x" t) Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.body) :
    ∃ p:ℤ, 0<p ∧ env "p"=(p:ℝ) := by
  have g1:=gs _ (show Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions[1]! ∈ Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions by simp [Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction])
  have g2:=gs _ (show Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions[2]! ∈ Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions by simp [Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction])
  norm_num [Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g1 g2
  obtain ⟨p,hp⟩:=g1
  have ep := (intValue?_eq_some_iff _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by linarith),ep⟩

theorem arccosh_mul_quadratic_pow_div_x_applies_somewhere_real : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined FieldInterpretation.real (Function.update ρ "x" u) Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.body) ∧
    eval FieldInterpretation.real (Function.update ρ "x" t) Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.body≠0 := ⟨_,2,arccosh_over_x_reduction_nonvacuous_at_sample⟩

theorem arccosh_mul_quadratic_pow_div_x_not_holds_with_extra_conditions (extra : List Condition) (env:String→ℝ) (t:ℝ)
    (gs:∀ g∈Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions++extra,g.Holds .real env)
    (source:∀ᶠ u in 𝓝 t,Defined FieldInterpretation.real (Function.update env "x" u) Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.body) :
    ¬ ({Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction with conditions:=Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions++extra} : CalculusRule).Holds .real := by
  intro valid
  have h := (valid env gs t source).1 _ (show Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.integrals[0]!∈Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.integrals by simp [Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction])
  exact false_of_arccosh_log_weight_residual_defined env (fun g hg=>gs g (List.mem_append_left _ hg)) t h.self_of_nhds

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem m_and_n_integers_of_arccosh_sqrt_rule_conditions (env:String→ℝ) (_gs:∀ g∈Rubi.rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined FieldInterpretation.real (Function.update env "x" t) Rubi.rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [Rubi.rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction,Defined,eval,FieldInterpretation.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq_some_iff _ _).1 hj⟩,⟨k,(intValue?_eq_some_iff _ _).1 hk⟩⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem arccosh_power_times_sqrt_rule_applies_at_two :
    (∀ g∈Rubi.rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleWithMNegativeTwo true true)) ∧
    (∀ᶠ u in 𝓝 (2:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleWithMNegativeTwo true true) "x" u) Rubi.rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleWithMNegativeTwo true true) "x" 2) Rubi.rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleWithMNegativeTwo]
  · filter_upwards [eventually_gt_nhds (by norm_num :(1:ℝ)<2)] with z lo
    have pos : 0<z := by linarith
    have q:0< -1+z^2 := by nlinarith [mul_pos (by linarith:0<z-1) (by linarith:0<z+1)]
    norm_num [Rubi.rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleWithMNegativeTwo,lo.le,pos.ne'] ; simpa [abs_of_pos pos] using lo.le
  · have av:0<1+Real.arcosh 2 := by linarith [Real.arcosh_nonneg (by norm_num : (1:ℝ)≤2)]
    norm_num [Rubi.rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleWithMNegativeTwo,av.ne']

end

section
open OSR OSR.Calculus Filter Topology

theorem arccosh_weighted_root_applies_somewhere_real : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined FieldInterpretation.real (Function.update ρ "x" u) Rubi.rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.body) ∧
    eval FieldInterpretation.real (Function.update ρ "x" t) Rubi.rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.body≠0 := ⟨_,2,arccosh_power_times_sqrt_rule_applies_at_two⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_three
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "atSample" simpArgs (location)? : tactic
macro_rules
  | `(tactic| atSample [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate (Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.sharedSampleAssignment (2) (-3)) (2) := by
  constructor
  · intro h hh
    simp only [Rubi.rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> atSample [Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.sharedSampleAssignment]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have hA := Real.arcosh_nonneg hw.le
    atSample [Rubi.rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.sharedSampleAssignment]
    exact ⟨hw.le, by positivity⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate_applies_somewhere_real : Rubi.Section07_01_04.RealRuleAppliesAtTwo Rubi.rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate (Rubi.Section07_01_04.inverseHyperbolicSampleAssignment (0) (1) (1)) := by
  constructor
  · intro c hc
    simp only [Rubi.rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.Section07_01_04.inverseHyperbolicSampleAssignment]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [Rubi.rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.Section07_01_04.inverseHyperbolicSampleAssignment]
    all_goals sampleBounds

theorem _root_.OSR.Rubi.rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate_applies_somewhere_real : Rubi.Section07_01_04.RealRuleAppliesAtTwo Rubi.rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate (Rubi.Section07_01_04.inverseHyperbolicSampleAssignment (0) (1) (1)) := by
  constructor
  · intro c hc
    simp only [Rubi.rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.Section07_01_04.inverseHyperbolicSampleAssignment]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [Rubi.rubi07_02_04Rule050XTimesQuadraticBinomialPowerTimesLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.Section07_01_04.inverseHyperbolicSampleAssignment]
    all_goals sampleBounds

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (1)) (2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(1:ℝ)) (b:=3) (by norm_num : _ < (2:ℝ)) (by norm_num : (2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi07_02_03Rule020TwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_four
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (-1)) (2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(1:ℝ)) (b:=3) (by norm_num : _ < (2:ℝ)) (by norm_num : (2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi07_02_04Rule045XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (1)) (2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(1:ℝ)) (b:=3) (by norm_num : _ < (2:ℝ)) (by norm_num : (2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

end

end OSR.Toolkit
