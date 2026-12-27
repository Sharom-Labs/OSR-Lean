module

public import OSR.Rubi.Chapter05.Section05_01_01.ProofsRule005PowerOfLinearInArcsinSubstitution
public import OSR.Rubi.Chapter05.Section05_01_01.ProofsRule006PowerOfLinearInArccosSubstitution
public import OSR.Rubi.Chapter05.Section05_01_02.ProofsRule013XPowerTimesPowerOfLinearInArcsinSubstitution
public import OSR.Rubi.Chapter05.Section05_01_02.ProofsRules014To016OfXPower
public import OSR.Rubi.Chapter05.Section05_01_03.ProofsRules017To029WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_01_04.ProofsRules001To002OfXAndQuadraticBinomialBySubstitution
public import OSR.Rubi.Chapter05.Section05_01_04.ProofsRules047To048OfXPowerAndQuadraticBinomialPowerBySubstitution
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules001To023WithPowersOfLinearInArccosOrArcsin
public import OSR.Rubi.Chapter05.Section05_01_06.ProofsRules026To031
public import OSR.Toolkit.RuleApplicability
public import OSR.Toolkit.SampleValues
public import OSRTest.Witnesses.SampleValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.String.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.Rubi.Chapter05.Section05_01_04.RuleLemmas
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.InverseHyperbolicCosine
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! Checks of rules (inverse sine): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unusedSimpArgs false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem p_positive_integer_of_arcsin_over_x_conditions (env:String→ℝ) (gs:∀ g∈Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions,g.Holds .real env)
    (t:ℝ) (_h:Defined FieldInterpretation.real (Function.update env "x" t) Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.body) :
    ∃ p:ℤ, 0<p ∧ env "p"=(p:ℝ) := by
  have g1:=gs _ (show Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions[1]! ∈ Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions by simp [Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction])
  have g2:=gs _ (show Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions[2]! ∈ Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions by simp [Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction])
  norm_num [Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g1 g2
  obtain ⟨p,hp⟩:=g1
  have ep := (intValue?_eq_some_iff _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by linarith),ep⟩

theorem arcsin_mul_quadratic_pow_div_x_applies_somewhere_real : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined FieldInterpretation.real (Function.update ρ "x" u) Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.body) ∧
    eval FieldInterpretation.real (Function.update ρ "x" t) Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.body≠0 := ⟨_,(1/2),arcsin_over_x_reduction_applies_near_half⟩

theorem arcsin_mul_quadratic_pow_div_x_not_holds_with_extra_conditions (extra : List Condition) (env:String→ℝ) (t:ℝ)
    (gs:∀ g∈Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions++extra,g.Holds .real env)
    (source:∀ᶠ u in 𝓝 t,Defined FieldInterpretation.real (Function.update env "x" u) Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.body) :
    ¬ ({Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction with conditions:=Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions++extra} : CalculusRule).Holds .real := by
  intro valid
  have h := (valid env gs t source).1 _ (show Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.integrals[0]!∈Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.integrals by simp [Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction])
  exact false_of_arcsin_log_weight_residual_defined env (fun g hg=>gs g (List.mem_append_left _ hg)) t h.self_of_nhds

theorem p_positive_integer_of_arccos_over_x_conditions (env:String→ℝ) (gs:∀ g∈Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions,g.Holds .real env)
    (t:ℝ) (_h:Defined FieldInterpretation.real (Function.update env "x" t) Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.body) :
    ∃ p:ℤ, 0<p ∧ env "p"=(p:ℝ) := by
  have g1:=gs _ (show Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions[1]! ∈ Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions by simp [Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction])
  have g2:=gs _ (show Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions[2]! ∈ Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions by simp [Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction])
  norm_num [Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g1 g2
  obtain ⟨p,hp⟩:=g1
  have ep := (intValue?_eq_some_iff _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by linarith),ep⟩

theorem arccos_mul_quadratic_pow_div_x_applies_somewhere_real : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined FieldInterpretation.real (Function.update ρ "x" u) Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.body) ∧
    eval FieldInterpretation.real (Function.update ρ "x" t) Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.body≠0 := ⟨_,(1/2),arccos_over_x_reduction_applies_near_half⟩

theorem arccos_mul_quadratic_pow_div_x_not_holds_with_extra_conditions (extra : List Condition) (env:String→ℝ) (t:ℝ)
    (gs:∀ g∈Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions++extra,g.Holds .real env)
    (source:∀ᶠ u in 𝓝 t,Defined FieldInterpretation.real (Function.update env "x" u) Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.body) :
    ¬ ({Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction with conditions:=Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions++extra} : CalculusRule).Holds .real := by
  intro valid
  have h := (valid env gs t source).1 _ (show Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.integrals[0]!∈Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.integrals by simp [Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction])
  exact false_of_arccos_log_weight_residual_defined env (fun g hg=>gs g (List.mem_append_left _ hg)) t h.self_of_nhds

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem m_and_n_integers_of_arcsin_sqrt_rule_conditions (env:String→ℝ) (_gs:∀ g∈Rubi.rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined FieldInterpretation.real (Function.update env "x" t) Rubi.rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [Rubi.rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq_some_iff _ _).1 hj⟩,⟨k,(intValue?_eq_some_iff _ _).1 hk⟩⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem arcsin_power_times_sqrt_rule_applies_at_half :
    (∀ g∈Rubi.rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false) "x" u) Rubi.rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false) "x" (1/2)) Rubi.rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleWithMNegativeTwo]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [Rubi.rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleWithMNegativeTwo,lo.ne',hi.le,a1,l,sq_nonneg]
  · have av:0<1+Real.arcsin (1/2) := by linarith [Real.arcsin_nonneg.mpr (by norm_num : (0:ℝ)≤1/2)]
    norm_num [Rubi.rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleWithMNegativeTwo,av.ne']

end

section
open OSR OSR.Calculus Filter Topology

theorem arcsin_weighted_root_applies_somewhere_real : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined FieldInterpretation.real (Function.update ρ "x" u) Rubi.rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.body) ∧
    eval FieldInterpretation.real (Function.update ρ "x" t) Rubi.rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.body≠0 := ⟨_,(1/2),arcsin_power_times_sqrt_rule_applies_at_half⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem m_and_n_integers_of_arccos_sqrt_rule_conditions (env:String→ℝ) (_gs:∀ g∈Rubi.rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions,g.Holds .real env)
    (t:ℝ) (h:Defined FieldInterpretation.real (Function.update env "x" t) Rubi.rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body) :
    (∃ j:ℤ,env "m"=(j:ℝ)) ∧ ∃ k:ℤ,env "n"=(k:ℝ) := by
  norm_num [Rubi.rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real] at h
  have m : ∃ j,intValue? (env "m")=some j := by grind
  have n : ∃ j,intValue? (env "n")=some j := by grind
  obtain ⟨j,hj⟩:=m
  obtain ⟨k,hk⟩:=n
  exact ⟨⟨j,(intValue?_eq_some_iff _ _).1 hj⟩,⟨k,(intValue?_eq_some_iff _ _).1 hk⟩⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem arccos_power_times_sqrt_rule_applies_at_half :
    (∀ g∈Rubi.rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false) "x" u) Rubi.rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false) "x" (1/2)) Rubi.rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleWithMNegativeTwo]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [Rubi.rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleWithMNegativeTwo,lo.ne',hi.le,a1,l,sq_nonneg]
  · have av:0<1+Real.arccos (1/2) := by linarith [Real.arccos_nonneg (1/2)]
    norm_num [Rubi.rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleWithMNegativeTwo,av.ne']

end

section
open OSR OSR.Calculus Filter Topology

theorem arccos_weighted_root_applies_somewhere_real : ∃ (ρ:String→ℝ) (t:ℝ),
    (∀ g∈Rubi.rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions,g.Holds .real ρ) ∧
    (∀ᶠ u in 𝓝 t,Defined FieldInterpretation.real (Function.update ρ "x" u) Rubi.rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body) ∧
    eval FieldInterpretation.real (Function.update ρ "x" t) Rubi.rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body≠0 := ⟨_,(1/2),arccos_power_times_sqrt_rule_applies_at_half⟩

end

section
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem lt_upper_bound_of_eventually_le_of_derivative_ne_zero {f : ℝ → ℝ} {u t slope : ℝ} (df : HasDerivAt f slope t)
    (ns : slope ≠ 0) (dom : ∀ᶠ w in 𝓝 t, f w ≤ u) : f t < u := by
  rcases dom.self_of_nhds.lt_or_eq with hl|he
  · exact hl
  · have hmax : IsLocalMax f t := by
      change ∀ᶠ w in 𝓝 t, f w ≤ f t
      rwa [he]
    exact False.elim (ns (hmax.hasDerivAt_eq_zero df))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

set_option maxHeartbeats 280000 in
theorem _root_.OSR.Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate_holds_real_integer_exponents : Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.Holds .real := by
  apply substitution_holds_real_of_local_scale Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.body (Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.integrals[0]!).2 (Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.substs[0]!).2 (_root_.OSR.Toolkit.leftFactorOrOne Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate,Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy, Defined,eval,FieldInterpretation.real,hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate,Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy, Defined,eval,FieldInterpretation.real,hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ (show Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.conditions[0]! ∈ _ by simp [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate,Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy])
  ruleSimp [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate,Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,ep,en] at g0
  have g2 := hcs _ (show Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.conditions[2]! ∈ _ by simp [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate,Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy])
  ruleSimp [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate,Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,ep,en] at g2
  have g3 := hcs _ (show Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.conditions[3]! ∈ _ by simp [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate,Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy])
  ruleSimp [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate,Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,ep,en] at g3
  have np : (kp:ℝ) ≠ 0 := by exact_mod_cast g3
  have pn : 0<kn := by exact_mod_cast g2
  have dom := hF.self_of_nhds
  ruleSimp [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate, Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy, _root_.OSR.Toolkit.leftFactorOrOne,Defined,eval,FieldInterpretation.real, ep,en] at dom
  have tz : t ≠0 := by tauto
  have az : env "a" ≠0 := by assumption
  have vv := mul_ne_zero az (zpow_ne_zero kp tz)
  have hu := (hasDerivAt_zpow kp t (Or.inl tz)).const_mul (env "a")
  have nn := mul_ne_zero az (mul_ne_zero np (zpow_ne_zero (kp-1) tz))
  have lo := lt_of_eventually_le_of_hasDerivAt_ne_zero hu nn (u:=(-1)) (by
    filter_upwards [hF] with w hw
    ruleSimp [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate, Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy, _root_.OSR.Toolkit.leftFactorOrOne,Defined,eval,FieldInterpretation.real, ep,en] at hw
    tauto)
  have hi := lt_upper_bound_of_eventually_le_of_derivative_ne_zero hu nn (u:=1) (by
    filter_upwards [hF] with w hw
    ruleSimp [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate, Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy, _root_.OSR.Toolkit.leftFactorOrOne,Defined,eval,FieldInterpretation.real, ep,en] at hw
    tauto)
  have pos : 0 < 1-(env "a"*t^kp)^2 := by nlinarith only [mul_pos (sub_pos.mpr hi) (sub_pos.mpr lo)]
  have hangle := (Real.hasDerivAt_arccos lo.ne' hi.ne).comp t hu
  have hcos := Real.cos_arccos lo.le hi.le
  have vn : Real.cos (Real.arccos (env "a"*t^kp)) ≠0 := by rw [hcos]; exact vv
  have coW : ∀ᶠ w in 𝓝 (Real.arccos (env "a"*t^kp)), Real.cos w≠0 := Real.continuous_cos.continuousAt.tendsto.eventually (eventually_ne_nhds vn)
  have rn := (Real.sqrt_pos.2 pos).ne'
  have gf (w:ℝ) : eval FieldInterpretation.real (Function.update env "x" w) (Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate.substs[0]!).2 = Real.arccos (env "a"*w^kp) := by
    ruleSimp [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate,Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy,eval,FieldInterpretation.real,ep]
  refine ⟨-((kp:ℝ)⁻¹),(-(Real.sqrt (1-(env "a"*t^kp)^2))⁻¹)*(env "a"*((kp:ℝ)*t^(kp-1))),?_,?_,?_,?_⟩
  · filter_upwards [hF] with w hw
    ruleSimp [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate, Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy, _root_.OSR.Toolkit.leftFactorOrOne,Defined,eval,FieldInterpretation.real, ep,en] at hw ⊢
    tauto
  · rw [gf]
    filter_upwards [coW] with w hw
    ruleSimp [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate, Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy, _root_.OSR.Toolkit.leftFactorOrOne,Defined,eval,FieldInterpretation.real, ep,en]
    exact ⟨fun hn => False.elim (by omega),hw⟩
  · simp only [gf]
    exact hangle.congr_deriv (by ring)
  · ruleSimp [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate, Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy, _root_.OSR.Toolkit.leftFactorOrOne,Defined,eval,FieldInterpretation.real, ep,en, Real.tan_arccos]
    generalize Real.arccos (env "a"*t^kp)^kn=B
    generalize Real.sqrt (1-(env "a"*t^kp)^2)=R at rn ⊢
    rw [zpow_eq_zpow_pred_mul_self (x:=t) (k:=kp) (fun _ => tz)]
    have nz := zpow_ne_zero (kp-1) tz
    field_simp [np,tz,az,nz,rn]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

theorem _root_.OSR.Rubi.rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi05_01_02Rule013XPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

theorem _root_.OSR.Rubi.rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi05_01_02Rule014XPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

theorem _root_.OSR.Rubi.rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

theorem _root_.OSR.Rubi.rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

theorem _root_.OSR.Rubi.rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

theorem _root_.OSR.Rubi.rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerateCopy_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerateCopy (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerateCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    have sq : 0 < 1 + -w^2 := by nlinarith only [mul_pos (sub_pos.mpr h₂) (show 0 < 1+w by linarith)]
    have rn := (Real.sqrt_pos.2 sq).ne'
    norm_num [Rubi.rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment, abs_of_pos h₁, rn]
    all_goals domainCheck

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_four
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

theorem _root_.OSR.Rubi.rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (-1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

end

end OSR.Toolkit
