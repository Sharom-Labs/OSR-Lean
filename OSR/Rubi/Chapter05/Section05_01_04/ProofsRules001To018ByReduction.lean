module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules001To060
public import OSR.Toolkit.General
public import OSR.Toolkit.InverseSine
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter05.Section05_01.Lemmas
import OSR.Rubi.Chapter05.Section05_01_04.Lemmas
import OSR.Rubi.Chapter05.Section05_01_04.RuleLemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .tan (.var "x"))))]
  substs := [("I1", (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 19408
  description := "RUBI 5.1.4 #1"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:1" "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#1"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

set_option maxHeartbeats 1000000 in
theorem rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  apply substitutionHolds_of_chain_rule_pointwise DerivativeLaws.real rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate.body (rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate.integrals[0]!).2 (rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g3
  have bound := Toolkit.mem_open_interval_of_eventually_closed (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hw
    clear * - hw
    tauto)
  have rad := one_sub_sq_mul_sq_pos bound
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have co := Real.cos_arcsin (env "c"*t)
  rw [sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg] at co
  have si := Real.sin_arcsin bound.1.le bound.2.le
  have hh := hF.self_of_nhds
  ruleSimp [rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hd : env "d"≠0 := by intro hz; simp [hz] at he; tauto
  have hc : env "c"≠0 := by intro hz; simp [hz] at he; tauto
  have fac : env "d"+env "e"*t^2 = env "d"*(1+ -((env "c")^2*t^2)) := by rw [he]; ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, co, si, Real.tan_eq_sin_div_cos]
  case refine_6 =>
    rw [fac]
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at r0 r2 ⊢
    rw [← r2]
    rw [he]
    finishField
  all_goals basicGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .cot (.var "x"))))]
  substs := [("I1", (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 19341
  description := "RUBI 5.1.4 #2"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:2" "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#2"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

set_option maxHeartbeats 1000000 in
theorem rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  apply substitutionHolds_of_chain_rule_pointwise DerivativeLaws.real rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate.body (rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate.integrals[0]!).2 (rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g3
  have bound := Toolkit.mem_open_interval_of_eventually_closed (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hw
    clear * - hw
    tauto)
  have rad := one_sub_sq_mul_sq_pos bound
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have co := Real.sin_arccos (env "c"*t)
  rw [sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg] at co
  have si := Real.cos_arccos bound.1.le bound.2.le
  have hh := hF.self_of_nhds
  ruleSimp [rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hd : env "d"≠0 := by intro hz; simp [hz] at he; tauto
  have hc : env "c"≠0 := by intro hz; simp [hz] at he; tauto
  have fac : env "d"+env "e"*t^2 = env "d"*(1+ -((env "c")^2*t^2)) := by rw [he]; ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, co, si, Real.tan_eq_sin_div_cos]
  case refine_6 =>
    rw [fac]
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at r0 r2 ⊢
    rw [← r2]
    rw [he]
    finishField
  all_goals basicGuard

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.intValue_real_half_eq_none
open OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem Section05_01_04.rubi05_01_04_version4_16_rule003_applies_on_unit_interval : RealRuleAppliesOnUnitInterval rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCopySecond (inverseSineSampleAssignment 0 1 0 1) := by
  constructor
  · intro c hc
    simp only [rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCopySecond, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]
  · intro t ht
    rcases ht with ⟨hpos, hlt⟩
    have ha : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.2 hpos.le
    have hb : 0 ≤ Real.arccos t := Real.arccos_nonneg t
    envNorm [rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCopySecond, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]
    all_goals (repeat' apply And.intro) <;> linarith

theorem Section05_01_04.rubi05_01_04_version4_16_rule004_applies_on_unit_interval : RealRuleAppliesOnUnitInterval rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCopySecond (inverseSineSampleAssignment 0 1 0 1) := by
  constructor
  · intro c hc
    simp only [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCopySecond, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]
  · intro t ht
    rcases ht with ⟨hpos, hlt⟩
    have ha : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.2 hpos.le
    have hb : 0 ≤ Real.arccos t := Real.arccos_nonneg t
    envNorm [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCopySecond, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]
    all_goals (repeat' apply And.intro) <;> linarith

theorem Section05_01_04.rubi05_01_04_version4_16_rule007_applies_on_unit_interval : RealRuleAppliesOnUnitInterval rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCopySecond (inverseSineSampleAssignment (-3) 1 0 1) := by
  constructor
  · intro c hc
    simp only [rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCopySecond, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]
  · intro t ht
    rcases ht with ⟨hpos, hlt⟩
    have ha : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.2 hpos.le
    have hb : 0 ≤ Real.arccos t := Real.arccos_nonneg t
    envNorm [rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCopySecond, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]
    all_goals (repeat' apply And.intro) <;> linarith

theorem Section05_01_04.rubi05_01_04_version4_16_rule008_applies_on_unit_interval : RealRuleAppliesOnUnitInterval rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond (inverseSineSampleAssignment (-3) 1 0 1) := by
  constructor
  · intro c hc
    simp only [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]
  · intro t ht
    rcases ht with ⟨hpos, hlt⟩
    have ha : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.2 hpos.le
    have hb : 0 ≤ Real.arccos t := Real.arccos_nonneg t
    envNorm [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]
    all_goals (repeat' apply And.intro) <;> linarith

/-- `rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerate`, stated through its shared definition. -/
def rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerate : CalculusRule := rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCopySecond

/-- counterexample: the source is defined on (0,1). With p=0 the residual asks the integer-exponent interpreter to evaluate an odd half-integer power at x=1/2. -/
theorem rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerate_not_holds_real_integer_exponents : ¬ rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerate.Holds .real := by
  show ¬ rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCopySecond.Holds .real
  obtain ⟨guards, source⟩ := Section05_01_04.rule_applies_near_half Section05_01_04.rubi05_01_04_version4_16_rule003_applies_on_unit_interval
  apply not_reductionHolds_of_residual_integrand_undefined _ (1/2:ℝ) guards source
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCopySecond, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]

/-- `rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerate`, stated through its shared definition. -/
def rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerate : CalculusRule := rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCopySecond

/-- counterexample: the source is defined on (0,1). With p=0 the residual asks the integer-exponent interpreter to evaluate an odd half-integer power at x=1/2. -/
theorem rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerate_not_holds_real_integer_exponents : ¬ rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerate.Holds .real := by
  show ¬ rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCopySecond.Holds .real
  obtain ⟨guards, source⟩ := Section05_01_04.rule_applies_near_half Section05_01_04.rubi05_01_04_version4_16_rule004_applies_on_unit_interval
  apply not_reductionHolds_of_residual_integrand_undefined _ (1/2:ℝ) guards source
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCopySecond, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]

/-- `rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerate`, stated through its shared definition. -/
def rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerate : CalculusRule := rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCopySecond

/-- counterexample: the source is defined on (0,1). With p=0 the residual asks the integer-exponent interpreter to evaluate an odd half-integer power at x=1/2. -/
theorem rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerate_not_holds_real_integer_exponents : ¬ rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerate.Holds .real := by
  show ¬ rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCopySecond.Holds .real
  obtain ⟨guards, source⟩ := Section05_01_04.rule_applies_near_half Section05_01_04.rubi05_01_04_version4_16_rule007_applies_on_unit_interval
  apply not_reductionHolds_of_residual_integrand_undefined _ (1/2:ℝ) guards source
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCopySecond, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]

/-- `rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate`, stated through its shared definition. -/
def rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate : CalculusRule := rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond

/-- counterexample: the source is defined on (0,1). With p=0 the residual asks the integer-exponent interpreter to evaluate an odd half-integer power at x=1/2. -/
theorem rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate_not_holds_real_integer_exponents : ¬ rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate.Holds .real := by
  show ¬ rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond.Holds .real
  obtain ⟨guards, source⟩ := Section05_01_04.rule_applies_near_half Section05_01_04.rubi05_01_04_version4_16_rule008_applies_on_unit_interval
  apply not_reductionHolds_of_residual_integrand_undefined _ (1/2:ℝ) guards source
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction_not_holds_real_integer_exponents : ¬ rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.body rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.result rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false) (1/2) Toolkit.arcsin_over_x_reduction_applies_near_half.1 Toolkit.arcsin_over_x_reduction_applies_near_half.2.1
  exact ⟨rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.integrals[0]!, by simp [rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction],Toolkit.false_of_arcsin_log_weight_residual_defined _ Toolkit.arcsin_over_x_reduction_applies_near_half.1 (1/2)⟩

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction_not_holds_real_integer_exponents : ¬ rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.body rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.result rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false) (1/2) Toolkit.arccos_over_x_reduction_applies_near_half.1 Toolkit.arccos_over_x_reduction_applies_near_half.2.1
  exact ⟨rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.integrals[0]!, by simp [rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction],Toolkit.false_of_arccos_log_weight_residual_defined _ Toolkit.arccos_over_x_reduction_applies_near_half.1 (1/2)⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_real_integer_exponents : rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.body rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.result rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.integrals
  intro env gs t source
  have g0:=gs _ (show rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions[0]! ∈ rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions by simp [rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction])
  have g1:=gs _ (show rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions[1]! ∈ rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions by simp [rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction])
  have g2:=gs _ (show rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions[2]! ∈ rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions by simp [rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction])
  norm_num [rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g0 g1 g2
  rcases hm:intValue? (env "m") with _ | m
  · have hs:=source.self_of_nhds
    simp [rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,hm] at hs
  have em:env "m"=(m:ℝ) := (intValue?_eq_some_iff _ _).1 hm
  have mm:m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith)
  have hcM:env "m"+1≠0 := by linarith
  have hm1:intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  have hm2:intValue? (env "m"+2)=some (m+2) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  have E : env "e"=env "d"*(-(env "c")^2) := by linarith
  have bounds := Section05_01.strict_bounds_of_eventually_bounds (env "c") t (by
    filter_upwards [source] with z hz
    norm_num [rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn] at hz
    tauto)
  have pos : 0<1+(-(env "c")^2)*t^2 := by nlinarith [mul_pos (by linarith[bounds.1]:0<1+env "c"*t) (by linarith[bounds.2]:0<1-env "c"*t)]
  have hs:=source.self_of_nhds
  norm_num [rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn] at hs
  have ft:env "f"*t≠0 := by intro bad;rw [mul_eq_zero] at bad;grind
  have hf:env "f"≠0 := left_ne_zero_of_mul ft
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤env "d" := by
    have H:0≤env "d"*(1+(-(env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := Toolkit.sqrt_quadratic_eq_sqrt_mul_sqrt 1 (env "d") (env "d") (-(env "c")^2) (env "e") hd (by ring) E
  let R : ℝ→ℝ := fun z=> Real.sqrt (1+(-(env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arcsin (env "c"*z))^j
  let M1 : ℝ→ℝ := fun z=>(env "f"*z)^(m+1)
  have rt : R t≠0 := (Real.sqrt_pos.mpr pos).ne'
  have cont:Continuous (fun z:ℝ=>1+(-(env "c")^2)*z^2) := by fun_prop
  have reg : ∀ᶠ z in 𝓝 t,0<1+(-(env "c")^2)*z^2 := (continuousAt_const (y:=0)).eventually_lt cont.continuousAt pos
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have aD : HasDerivAt (fun y:ℝ=>env "a"+env "b"*Real.arcsin (env "c"*y)) (((env "b"*env "c"))/R t) t := by
    apply ((((Real.hasDerivAt_arcsin bounds.1.ne' bounds.2.ne).comp t line).const_mul (env "b")).const_add (env "a")).congr_deriv
    dsimp [R]
    simp only [mul_pow,neg_mul,sub_eq_add_neg,div_eq_mul_inv]
    ring
  have pD : HasDerivAt P (((env "b"*env "c"))*env "n"*(env "a"+env "b"*Real.arcsin (env "c"*t))^(j-1)/R t) t := by
    apply ((hasDerivAt_zpow j (env "a"+env "b"*Real.arcsin (env "c"*t)) (Or.inr (by omega))).comp t aD).congr_deriv
    rw [en]
    ring
  have wD:HasDerivAt M1 ((env "m"+1)*(env "f"*t)^m*env "f") t := by
    apply ((hasDerivAt_zpow (m+1) (env "f"*t) (Or.inl ft)).comp t ((hasDerivAt_id' t).const_mul (env "f"))).congr_deriv
    simp only [add_sub_cancel_right]
    push_cast
    rw [em]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega
    simp only [neg_mul] at good rpos
    rcases hl with rfl | rfl <;> norm_num [rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn,hj,jn,j1,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢ <;> grind
  · filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    simp only [neg_mul] at good rpos
    norm_num [rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn,assignmentWithIntegralValues,jn,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢ ; grind
  · have sr:=slopes _ (show rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.integrals[0]!∈rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.integrals by simp [rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction])
    have ss:=slopes _ (show rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.integrals[1]!∈rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.integrals by simp [rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction])
    norm_num [rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn,hj,hm1,hm2,assignmentWithIntegralValues] at sr ss ⊢
    have S1:HasDerivAt (Φ "I1") (M1 t*(env "a"+env "b"*Real.arcsin (env "c"*t))^(j-1)) t := by simpa only [M1,sub_eq_add_neg] using sr
    have S2:HasDerivAt (Φ "I2") ((M1 t*(env "f"*t))*P t/R t) t := by
      convert ss using 1
      dsimp [M1,P,R]
      rw [show m+2=m+1+1 by ring,zpow_add_one₀ ft (m+1)]
      simp only [neg_mul,div_eq_mul_inv]
    have result := Toolkit.hasDerivAt_monomial_mul_sqrt_mul_power_recurrence R P M1 (Φ "I1") (Φ "I2") (Real.sqrt (env "d")) (-(env "c")^2) ((env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arcsin (env "c"*t))^(j-1)) (env "f") (env "m") ((env "f"*t)^m) t rt hf hcM (Toolkit.hasDerivAt_sqrt_const_add_mul_sq _ _ t pos) pD wD S1 S2
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg] with z hz
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [M1,P,R]
    rw [rq z]
    simp only [neg_mul,sub_eq_add_neg] at nz ⊢
    generalize Real.sqrt (1 + -((env "c")^2*z^2))=S at nz ⊢
    field_simp [nz,hf,hcM]

theorem rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_real_integer_exponents : rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.result rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals
  intro env gs t source
  have g0:=gs _ (show rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions[0]! ∈ rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions by simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
  have g1:=gs _ (show rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions[1]! ∈ rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions by simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
  have g2:=gs _ (show rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions[2]! ∈ rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions by simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
  norm_num [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g0 g1 g2
  rcases hm:intValue? (env "m") with _ | m
  · have hs:=source.self_of_nhds
    simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hm] at hs
  have em:env "m"=(m:ℝ) := (intValue?_eq_some_iff _ _).1 hm
  have mm:m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith)
  have hcM:env "m"+1≠0 := by linarith
  have hm1:intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  have hm2:intValue? (env "m"+2)=some (m+2) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  have E : env "e"=env "d"*(-(env "c")^2) := by linarith
  have bounds := Section05_01.strict_bounds_of_eventually_bounds (env "c") t (by
    filter_upwards [source] with z hz
    norm_num [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn] at hz
    tauto)
  have pos : 0<1+(-(env "c")^2)*t^2 := by nlinarith [mul_pos (by linarith[bounds.1]:0<1+env "c"*t) (by linarith[bounds.2]:0<1-env "c"*t)]
  have hs:=source.self_of_nhds
  norm_num [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn] at hs
  have ft:env "f"*t≠0 := by intro bad;rw [mul_eq_zero] at bad;grind
  have hf:env "f"≠0 := left_ne_zero_of_mul ft
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤env "d" := by
    have H:0≤env "d"*(1+(-(env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := Toolkit.sqrt_quadratic_eq_sqrt_mul_sqrt 1 (env "d") (env "d") (-(env "c")^2) (env "e") hd (by ring) E
  let R : ℝ→ℝ := fun z=> Real.sqrt (1+(-(env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arccos (env "c"*z))^j
  let M1 : ℝ→ℝ := fun z=>(env "f"*z)^(m+1)
  have rt : R t≠0 := (Real.sqrt_pos.mpr pos).ne'
  have cont:Continuous (fun z:ℝ=>1+(-(env "c")^2)*z^2) := by fun_prop
  have reg : ∀ᶠ z in 𝓝 t,0<1+(-(env "c")^2)*z^2 := (continuousAt_const (y:=0)).eventually_lt cont.continuousAt pos
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have aD : HasDerivAt (fun y:ℝ=>env "a"+env "b"*Real.arccos (env "c"*y)) ((-(env "b"*env "c"))/R t) t := by
    apply ((((Real.hasDerivAt_arccos bounds.1.ne' bounds.2.ne).comp t line).const_mul (env "b")).const_add (env "a")).congr_deriv
    dsimp [R]
    simp only [mul_pow,neg_mul,sub_eq_add_neg,div_eq_mul_inv]
    ring
  have pD : HasDerivAt P ((-(env "b"*env "c"))*env "n"*(env "a"+env "b"*Real.arccos (env "c"*t))^(j-1)/R t) t := by
    apply ((hasDerivAt_zpow j (env "a"+env "b"*Real.arccos (env "c"*t)) (Or.inr (by omega))).comp t aD).congr_deriv
    rw [en]
    ring
  have wD:HasDerivAt M1 ((env "m"+1)*(env "f"*t)^m*env "f") t := by
    apply ((hasDerivAt_zpow (m+1) (env "f"*t) (Or.inl ft)).comp t ((hasDerivAt_id' t).const_mul (env "f"))).congr_deriv
    simp only [add_sub_cancel_right]
    push_cast
    rw [em]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega
    simp only [neg_mul] at good rpos
    rcases hl with rfl | rfl <;> norm_num [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn,hj,jn,j1,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢ <;> grind
  · filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    simp only [neg_mul] at good rpos
    norm_num [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn,assignmentWithIntegralValues,jn,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢ ; grind
  · have sr:=slopes _ (show rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals[0]!∈rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals by simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
    have ss:=slopes _ (show rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals[1]!∈rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals by simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
    norm_num [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn,hj,hm1,hm2,assignmentWithIntegralValues] at sr ss ⊢
    have S1:HasDerivAt (Φ "I1") (M1 t*(env "a"+env "b"*Real.arccos (env "c"*t))^(j-1)) t := by simpa only [M1,sub_eq_add_neg] using sr
    have S2:HasDerivAt (Φ "I2") ((M1 t*(env "f"*t))*P t/R t) t := by
      convert ss using 1
      dsimp [M1,P,R]
      rw [show m+2=m+1+1 by ring,zpow_add_one₀ ft (m+1)]
      simp only [neg_mul,div_eq_mul_inv]
    have result := Toolkit.hasDerivAt_monomial_mul_sqrt_mul_power_recurrence R P M1 (Φ "I1") (Φ "I2") (Real.sqrt (env "d")) (-(env "c")^2) (-(env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arccos (env "c"*t))^(j-1)) (env "f") (env "m") ((env "f"*t)^m) t rt hf hcM (Toolkit.hasDerivAt_sqrt_const_add_mul_sq _ _ t pos) pD wD S1 S2
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg] with z hz
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [M1,P,R]
    rw [rq z]
    simp only [neg_mul,sub_eq_add_neg] at nz ⊢
    generalize Real.sqrt (1 + -((env "c")^2*z^2))=S at nz ⊢
    field_simp [nz,hf,hcM]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one

theorem Section05_01_04.real_intValue_add_one_sub_one (k : ℤ) : intValue? ((k:ℝ)+1 + -1) = some k :=
  (intValue?_eq_some_iff _ _).2 (by ring)

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

/-- Not the exported rule: an adjusted form of `rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerate` used for other variants. -/
def rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate : CalculusRule where
  id := "integration.rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.pow (.var "d") (.var "p"))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "p", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "n") (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12340
  description := "RUBI 5.1.4 #3"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:3" "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#3"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Rubi.Section05_01_04.real_intValue_add_one_sub_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

set_option maxHeartbeats 1600000 in
theorem rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate.body (leftSummandOrSelf rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate.result)
    ((rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate.integrals[0]!).2) (leftFactorOfRightSummandOrOne rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g3
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', ep, en] at hw
    clear * - hw
    tauto)
  have hrad := one_sub_sq_mul_sq_pos hh
  have hsr0 := (Real.sqrt_pos.2 hrad).ne'
  have hB0 := hrad.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hfact : (env "d"+env "e"*t^2) = env "d"*(1+ -((env "c")^2*t^2)) := by rw [heq]; ring
  have hDom := hF.self_of_nhds
  invSimp [rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', ep, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hDP : kp<0 → env "d" ≠ 0 := by
    intro hp hz
    apply hP hp
    rw [hfact,hz,zero_mul]
  have hnpos : 0<kn := by exact_mod_cast g1
  have he : env "e"≠0 := by assumption
  have hc : env "c"≠0 := by intro hz; rw [hz] at heq; simp at heq; exact he heq
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', ep, en]
  case refine_6 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hP, zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arcsin (env "c"*t))) (k:=kn) (by omega)]
    rw [hfact, mul_zpow]
    generalize (1+ -((env "c")^2*t^2))^kp=P
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))=V
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at hsr0 hsq ⊢
    generalize (env "d")^kp=D
    field_simp [*]
    rw [heq]
    ring_nf
    simp only [hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

/-- Not the exported rule: an adjusted form of `rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerate` used for other variants. -/
def rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate : CalculusRule where
  id := "integration.rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.pow (.var "d") (.var "p"))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "p", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "n") (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12330
  description := "RUBI 5.1.4 #4"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:4" "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#4"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Rubi.Section05_01_04.real_intValue_add_one_sub_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

set_option maxHeartbeats 1600000 in
theorem rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate.body (leftSummandOrSelf rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate.result)
    ((rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate.integrals[0]!).2) (leftFactorOfRightSummandOrOne rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g3
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', ep, en] at hw
    clear * - hw
    tauto)
  have hrad := one_sub_sq_mul_sq_pos hh
  have hsr0 := (Real.sqrt_pos.2 hrad).ne'
  have hB0 := hrad.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hfact : (env "d"+env "e"*t^2) = env "d"*(1+ -((env "c")^2*t^2)) := by rw [heq]; ring
  have hDom := hF.self_of_nhds
  invSimp [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', ep, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hDP : kp<0 → env "d" ≠ 0 := by
    intro hp hz
    apply hP hp
    rw [hfact,hz,zero_mul]
  have hnpos : 0<kn := by exact_mod_cast g1
  have he : env "e"≠0 := by assumption
  have hc : env "c"≠0 := by intro hz; rw [hz] at heq; simp at heq; exact he heq
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', ep, en]
  case refine_6 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hP, zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arccos (env "c"*t))) (k:=kn) (by omega)]
    rw [hfact, mul_zpow]
    generalize (1+ -((env "c")^2*t^2))^kp=P
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))=V
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at hsr0 hsq ⊢
    generalize (env "d")^kp=D
    field_simp [*]
    rw [heq]
    ring_nf
    simp only [hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

/-- Not the exported rule: an adjusted form of `rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerate` used for other variants. -/
def rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate : CalculusRule where
  id := "integration.rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.pow (.var "d") (.var "p"))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "n") (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12300
  description := "RUBI 5.1.4 #7"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:7" "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#7"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Rubi.Section05_01_04.real_intValue_add_one_sub_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

set_option maxHeartbeats 1600000 in
theorem rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate.body (leftSummandOrSelf rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate.result)
    ((rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate.integrals[0]!).2) (leftFactorOfRightSummandOrOne rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g4
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep, en] at hw
    clear * - hw
    tauto)
  have hrad := one_sub_sq_mul_sq_pos hh
  have hsr0 := (Real.sqrt_pos.2 hrad).ne'
  have hB0 := hrad.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hfact : (env "d"+env "e"*t^2) = env "d"*(1+ -((env "c")^2*t^2)) := by rw [heq]; ring
  have hDom := hF.self_of_nhds
  invSimp [rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hDP : kp<0 → env "d" ≠ 0 := by
    intro hp hz
    apply hP hp
    rw [hfact,hz,zero_mul]
  have hnpos : 0<kn := by exact_mod_cast g1
  have hM : km<0 → (env "f"*t)≠0 := by intro h; simp only [ne_eq,mul_eq_zero,not_or]; tauto
  have hrel : (km:ℝ) = -2*(kp:ℝ)-3 := by linarith only [g2]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep, en]
  case refine_6 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hP, zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arcsin (env "c"*t))) (k:=kn) (by omega)]
    rw [real_zpow_add_one_of_neg_imp_ne_zero hM]
    generalize (env "f"*t)^km=M
    rw [hfact, mul_zpow]
    generalize (1+ -((env "c")^2*t^2))^kp=P
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))=V
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at hsr0 hsq ⊢
    generalize (env "d")^kp=D
    field_simp [*]
    rw [heq]
    rw [hrel]
    ring_nf
    simp only [hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

/-- Not the exported rule: an adjusted form of `rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate` used for other variants. -/
def rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate : CalculusRule where
  id := "integration.rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.pow (.var "d") (.var "p"))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "n") (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12310
  description := "RUBI 5.1.4 #8"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:8" "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#8"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Rubi.Section05_01_04.real_intValue_add_one_sub_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

set_option maxHeartbeats 1600000 in
theorem rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.body (leftSummandOrSelf rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.result)
    ((rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.integrals[0]!).2) (leftFactorOfRightSummandOrOne rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g4
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep, en] at hw
    clear * - hw
    tauto)
  have hrad := one_sub_sq_mul_sq_pos hh
  have hsr0 := (Real.sqrt_pos.2 hrad).ne'
  have hB0 := hrad.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hfact : (env "d"+env "e"*t^2) = env "d"*(1+ -((env "c")^2*t^2)) := by rw [heq]; ring
  have hDom := hF.self_of_nhds
  invSimp [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hDP : kp<0 → env "d" ≠ 0 := by
    intro hp hz
    apply hP hp
    rw [hfact,hz,zero_mul]
  have hnpos : 0<kn := by exact_mod_cast g1
  have hM : km<0 → (env "f"*t)≠0 := by intro h; simp only [ne_eq,mul_eq_zero,not_or]; tauto
  have hrel : (km:ℝ) = -2*(kp:ℝ)-3 := by linarith only [g2]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep, en]
  case refine_6 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hP, zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arccos (env "c"*t))) (k:=kn) (by omega)]
    rw [real_zpow_add_one_of_neg_imp_ne_zero hM]
    generalize (env "f"*t)^km=M
    rw [hfact, mul_zpow]
    generalize (1+ -((env "c")^2*t^2))^kp=P
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))=V
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at hsr0 hsq ⊢
    generalize (env "d")^kp=D
    field_simp [*]
    rw [heq]
    rw [hrel]
    ring_nf
    simp only [hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate : CalculusRule :=
  { rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution with
    id := rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution.id ++ "Nondegenerate"
    result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "osrIntegral1"))
    integrals := [("osrIntegral1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.pow (.app2 .mul (.app1 .cos (.var "x")) (.app1 .sin (.var "x"))) (.int (-1)))))]
    substs := [("osrIntegral1", (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))]
    conditions := [(.eq (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.variableExpression "c") (Toolkit.integerExpression 2)) (Toolkit.variableExpression "d")) (Toolkit.variableExpression "e")) (Toolkit.integerExpression 0)), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.variableExpression "n")
    (Toolkit.integerExpression 0))] ++ [.ne (.var "c") (.int 0)] }

theorem rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  apply Toolkit.substitutionHolds_of_chain_rule rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate.body (rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate.integrals[0]!).2 (rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate.substs[0]!).2 (Section05_01.leftFactorOrSelf rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env guards t source
  have hc : env "c" ≠ 0 := by
    have g := guards (.ne (.var "c") (.int 0)) (by simp [rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate])
    simpa [Condition.Holds,Defined,eval] using g
  have ng := guards (.int (.var "n")) (by simp [rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate,rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.real] at ng
  obtain ⟨n, hn⟩ := ng
  have np := guards (.gt (.var "n") (.int 0)) (by simp [rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate,rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.real] at np
  have nz : ¬ n < 0 := by
    have eq := (intValue?_eq_some_iff _ _).1 hn
    rw [eq] at np
    exact_mod_cast not_lt_of_ge np.le
  normalise [rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate,rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution,Section05_01.leftFactorOrSelf,Defined,eval,FieldInterpretation.real,hn,nz] at source ⊢
  let c := env "c"
  have bound : ∀ᶠ w in 𝓝 t, -1 ≤ c*w ∧ c*w ≤ 1 := source.1.1.and source.1.2
  obtain ⟨hl,hu⟩ := Section05_01.neg_one_lt_mul_and_lt_one_of_eventually_le hc bound
  let y := Real.arccos (c*t)
  have ht : t ≠ 0 := source.2.1.self_of_nhds
  have cy : Real.cos y = c*t := Real.cos_arccos hl.le hu.le
  have cn : Real.cos y ≠ 0 := cy ▸ mul_ne_zero hc ht
  have p : 0 < 1-(c*t)^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0 < 1+c*t)]
  have sy := Real.sin_arccos (c*t)
  have sn : Real.sin y ≠ 0 := by change Real.sin (Real.arccos _) ≠ 0; rw [sy]; exact (Real.sqrt_pos.mpr p).ne'
  have dc := (Real.hasDerivAt_arccos (ne_of_gt hl) (ne_of_lt hu)).comp t ((hasDerivAt_id' t).const_mul c)
  have ge := guards _ (show rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution.conditions[0]! ∈ rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate,rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution])
  normalise [rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate,rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution,Condition.Holds,Defined,eval,FieldInterpretation.real] at ge
  have dd : env "d" ≠ 0 := by
    intro hz
    have en : env "e" = 0 := by simpa [hz] using ge
    have h := source.2.2.self_of_nhds
    simp [hz,en] at h
  have nearCos := Real.continuous_cos.continuousAt.eventually_ne cn
  have nearSin := Real.continuous_sin.continuousAt.eventually_ne sn
  refine ⟨dd,source.1,⟨nearCos,nearSin⟩,_,dc,?_⟩
  rw [Real.cos_arccos hl.le hu.le, sy]
  have qt := source.2.2.self_of_nhds
  have sq := Real.sq_sqrt p.le
  have rootnz := (Real.sqrt_pos.mpr p).ne'
  dsimp only [c] at *
  generalize he : Real.sqrt (1-(env "c"*t)^2) = S at sq rootnz ⊢
  field_simp [dd,hc,ht,rootnz,qt]
  have qt2 : env "d" + t^2 * env "e" ≠ 0 := by simpa [mul_comm] using qt
  field_simp [qt2]
  clear * - ge sq
  grobner

end

section
open OSR OSR.Calculus

/-- Corrected variant of `integration.rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected : CalculusRule := { rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate with
  id := "integration.rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected"
  provenance := { rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected_holds_real_integer_exponents : rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected.Holds .real := rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents

/-- Corrected variant of `integration.rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected : CalculusRule := { rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate with
  id := "integration.rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected"
  provenance := { rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected_holds_real_integer_exponents : rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected.Holds .real := rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate_holds_real_integer_exponents

/-- Corrected variant of `integration.rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected : CalculusRule := { rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate with
  id := "integration.rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected"
  provenance := { rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected_holds_real_integer_exponents : rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected.Holds .real := rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents

/-- Corrected variant of `integration.rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected : CalculusRule := { rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate with
  id := "integration.rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected"
  provenance := { rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected_holds_real_integer_exponents : rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.Holds .real := rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.4 #3: lowering `n` by 1. -/
theorem rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (rp : RootDefinedPowerLaws I P) (rm : RootOfProductLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected.conditions
      rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected.body rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected.result
      rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected, rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hbw5 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + (-(c ^ 2 * x ^ 2))) p :=
    (hbbr3.and hbbs3).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw50 := K.ne_zero _ _ hbw5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsin (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrm : P.powDefined d p ∧
      P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p =
        P.pow d p * P.pow (1 + (-(c ^ 2 * t ^ 2))) p := by
    have h := hba.self_of_nhds
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) by ring] at h ⊢
    exact rm.mul _ _ _ hbbr3.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)) h
  have hme := hrm.1
  have hg1 : ¬(-(c ^ 2 * d)) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n / (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  simp only [hrm.2]
  clear hba hbb hbc hbbr3 hbbs3 hbw5 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W4 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize P.pow (1 + (-(c ^ 2 * t ^ 2))) p = W5 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize P.pow d p = W6 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z2 = z3 at *
  generalize hz6 : 1 + (-(c ^ 2 * t ^ 2)) = z6 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3 hz6
  grind

theorem rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected_holds_real : rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected.HoldsForAllExponents .real :=
  rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real RootDefinedPowerLaws.real RootOfProductLaws.real
    StrictOrderLaws.real

/-- 5.1.4 #4: lowering `n` by 1. -/
theorem rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (rp : RootDefinedPowerLaws I P) (rm : RootOfProductLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected.conditions
      rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected.body rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected.result
      rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected, rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hbw5 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + (-(c ^ 2 * x ^ 2))) p :=
    (hbbr3.and hbbs3).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw50 := K.ne_zero _ _ hbw5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrm : P.powDefined d p ∧
      P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p =
        P.pow d p * P.pow (1 + (-(c ^ 2 * t ^ 2))) p := by
    have h := hba.self_of_nhds
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) by ring] at h ⊢
    exact rm.mul _ _ _ hbbr3.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)) h
  have hme := hrm.1
  have hg1 : ¬(-(c ^ 2 * d)) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  simp only [hrm.2]
  clear hba hbb hbc hbbr3 hbbs3 hbw5 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W4 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize P.pow (1 + (-(c ^ 2 * t ^ 2))) p = W5 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize P.pow d p = W6 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z2 = z3 at *
  generalize hz6 : 1 + (-(c ^ 2 * t ^ 2)) = z6 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3 hz6
  grind

theorem rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected_holds_real : rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected.HoldsForAllExponents .real :=
  rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real RootDefinedPowerLaws.real RootOfProductLaws.real
    StrictOrderLaws.real

/-- 5.1.4 #7: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (rp : RootDefinedPowerLaws I P) (rm : RootOfProductLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected.conditions
      rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected.body rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected.result
      rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected, rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrectedTemplate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, he2, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbcn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hbw6 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + (-(c ^ 2 * x ^ 2))) p :=
    (hbcr4.and hbcs4).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw60 := K.ne_zero _ _ hbw6.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsin (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrm : P.powDefined d p ∧
      P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p =
        P.pow d p * P.pow (1 + (-(c ^ 2 * t ^ 2))) p := by
    have h := hbb.self_of_nhds
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) by ring] at h ⊢
    exact rm.mul _ _ _ hbcr4.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)) h
  have hme := hrm.1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hbc.self_of_nhds
    hbcs40 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n / (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  simp only [hrm.2]
  clear hba hbb hbc hbd hbcr4 hbcs4 hbw6 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W4 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize P.pow (1 + (-(c ^ 2 * t ^ 2))) p = W5 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize P.pow (f * t) (m + 1) = W6 at *
  generalize P.pow (f * t) m = W7 at *
  generalize P.pow d p = W8 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * z2 = z4 at *
  generalize hz7 : 1 + (-(c ^ 2 * t ^ 2)) = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4 hz7
  grind

theorem rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected_holds_real : rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected.HoldsForAllExponents .real :=
  rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionNondegenerateCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real RootDefinedPowerLaws.real RootOfProductLaws.real
    StrictOrderLaws.real

/-- 5.1.4 #8: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (rp : RootDefinedPowerLaws I P) (rm : RootOfProductLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.conditions
      rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.body rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.result
      rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected, rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, he2, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbcn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hbc.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hbw6 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + (-(c ^ 2 * x ^ 2))) p :=
    (hbcr4.and hbcs4).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw60 := K.ne_zero _ _ hbw6.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrm : P.powDefined d p ∧
      P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p =
        P.pow d p * P.pow (1 + (-(c ^ 2 * t ^ 2))) p := by
    have h := hbb.self_of_nhds
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) by ring] at h ⊢
    exact rm.mul _ _ _ hbcr4.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)) h
  have hme := hrm.1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hbc.self_of_nhds
    hbcs40 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  simp only [hrm.2]
  clear hba hbb hbc hbd hbcr4 hbcs4 hbw6 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W4 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize P.pow (1 + (-(c ^ 2 * t ^ 2))) p = W5 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize P.pow (f * t) (m + 1) = W6 at *
  generalize P.pow (f * t) m = W7 at *
  generalize P.pow d p = W8 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * z2 = z4 at *
  generalize hz7 : 1 + (-(c ^ 2 * t ^ 2)) = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4 hz7
  grind

theorem rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected_holds_real : rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.HoldsForAllExponents .real :=
  rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real RootDefinedPowerLaws.real RootOfProductLaws.real
    StrictOrderLaws.real

/-- 5.1.4 #17: splitting into two integrals. -/
theorem rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions
      rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.body rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.result
      rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, hl1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbcn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsin (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbcr4, hbcs4] with x hba hbb hbc hbd hbcr4 hbcs4
    have hba0 := K.ne_zero _ _ hba
    have hbd0 := K.ne_zero _ _ hbd
    have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hbb2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v))
    hbd.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2)))
    hbc.self_of_nhds hbcs40 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbcr4.self_of_nhds hbcs4u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_inv hbcs40)).const_mul _).fun_mul h1).fun_neg)).fun_add
    ((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbb.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbcr4.self_of_nhds hbcs4u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_inv
    hbcs40)).const_mul _).fun_mul h2)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n / (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbcr4 hbcs4 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z3 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * z3 = z4 at *
  obtain ⟨kk, rfl⟩ : ∃ kk, z1 = kk * z2 := ⟨z1 * z2⁻¹, by field_simp⟩
  obtain rfl : d = kk ^ 2 :=
    mul_right_cancel₀ hbcs4u0 (by linear_combination -hbb2 + kk ^ 2 * hbcr42)
  have hkk : kk ≠ 0 := by
    rintro rfl
    simp at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_real : rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.HoldsForAllExponents .real :=
  rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_complex : rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.HoldsForAllExponents .complex :=
  rubi05_01_04Rule017XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 5.1.4 #18: splitting into two integrals. -/
theorem rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions
      rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.result
      rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, hl1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbcn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hbc.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbcr4, hbcs4] with x hba hbb hbc hbd hbcr4 hbcs4
    have hba0 := K.ne_zero _ _ hba
    have hbd0 := K.ne_zero _ _ hbd
    have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hbb2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v))
    hbd.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2)))
    hbc.self_of_nhds hbcs40 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbcr4.self_of_nhds hbcs4u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_inv hbcs40)).const_mul _).fun_mul h1)).fun_add
    ((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbb.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbcr4.self_of_nhds hbcs4u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_inv
    hbcs40)).const_mul _).fun_mul h2)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbcr4 hbcs4 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z3 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * z3 = z4 at *
  obtain ⟨kk, rfl⟩ : ∃ kk, z1 = kk * z2 := ⟨z1 * z2⁻¹, by field_simp⟩
  obtain rfl : d = kk ^ 2 :=
    mul_right_cancel₀ hbcs4u0 (by linear_combination -hbb2 + kk ^ 2 * hbcr42)
  have hkk : kk ≠ 0 := by
    rintro rfl
    simp at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_real : rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .real :=
  rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_complex : rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .complex :=
  rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

namespace OSR.Rubi
section
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
theorem rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.body rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.result rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  simp only [show (1 + -(c * x) ^ 2 : 𝕜) = 1 + -1 * c ^ 2 * x ^ 2 from by ring]
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination -(d * (c * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination -(d * (c * x - 1)) * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * d ^ k1 * (c * x - 1) ^ k1 * (c * x + 1) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow])
  have hp2 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H1)
      (by push_cast; ring) (rfl)
  have hz1 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : (c * x - 1) ^ (k1 - 1) = (c * x - 1) ^ k1 * (c * x - 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : (c * x + 1) ^ (k1 - 1) = (c * x + 1) ^ k1 * (c * x + 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜) + -1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  have hn3 : 1 + -1 * c ^ 2 * x ^ 2 ≠ 0 := by
    rw [show 1 + -1 * c ^ 2 * x ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hb1 : (1 + -1 * c ^ 2 * x ^ 2) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹) := by
    rw [show 1 + -1 * c ^ 2 * x ^ 2 = (-1 : 𝕜) * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, hz1, hz3, hz4]
  have hp4 := L.pow_eq_of_half_integer_exponent (v := 1 + -1 * c ^ 2 * x ^ 2) (e := (k1 : 𝕜) + -1 * 1 * 2⁻¹) (r := I.root (1 + -1 * c ^ 2 * x ^ 2) 2 * ((-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹))) (k1 - 1) (L.root_pow _ _ ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H6))) hn3)
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜) + -1 * 1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.2) H4 (by ring)
  refine ⟨⟨hp4.1, ⟨hp5.1, H6⟩, H7⟩, ⟨⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, hp2.1, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, fun _ => FunctionHasDerivativeAt.arcsin ic H6 hn4 rfl⟩, ?_⟩
  have hs1 := L.root_sq (1 + -1 * c ^ 2 * x ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H6)))
  refine eq_of_eq_add_mul_sub (((-1 : 𝕜) ^ k1 * (c * x + 1) ^ k1 * (c * x - 1) ^ k1 * d ^ k1 * b * c) / (2 * (k1 : 𝕜) * I.root (1 + -1 * c ^ 2 * x ^ 2) 2 * (c * x - 1) * (c * x + 1))) hs1 ?_
  have hx1 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : I.root (1 + -1 * c ^ 2 * x ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H6)) hn3)
  have hn5 : c * x - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize (-1 : 𝕜) ^ k1 = X1 at *
  generalize d ^ k1 = X2 at *
  generalize (c * x - 1) ^ k1 = X3 at *
  generalize (c * x + 1) ^ k1 = X4 at *
  generalize I.root (1 + -1 * c ^ 2 * x ^ 2) 2 = X5 at *
  generalize I.fn .arcsin (c * x) = X6 at *
  generalize eD1 : c * x - 1 = D1 at *
  generalize eD2 : c * x + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction_holds_real : rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.HoldsForAllExponents .real := rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction_holds_complex : rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.HoldsForAllExponents .complex := rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction_holds_of_laws InterpretationLaws.complex .complex

end

end
end OSR.Rubi

namespace OSR.Rubi
section
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
theorem rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.body rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.result rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  simp only [show (1 + -(c * x) ^ 2 : 𝕜) = 1 + -1 * c ^ 2 * x ^ 2 from by ring]
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination -(d * (c * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination -(d * (c * x - 1)) * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * d ^ k1 * (c * x - 1) ^ k1 * (c * x + 1) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow])
  have hp2 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H1)
      (by push_cast; ring) (rfl)
  have hz1 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : (c * x - 1) ^ (k1 - 1) = (c * x - 1) ^ k1 * (c * x - 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : (c * x + 1) ^ (k1 - 1) = (c * x + 1) ^ k1 * (c * x + 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜) + -1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  have hn3 : 1 + -1 * c ^ 2 * x ^ 2 ≠ 0 := by
    rw [show 1 + -1 * c ^ 2 * x ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hb1 : (1 + -1 * c ^ 2 * x ^ 2) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹) := by
    rw [show 1 + -1 * c ^ 2 * x ^ 2 = (-1 : 𝕜) * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, hz1, hz3, hz4]
  have hp4 := L.pow_eq_of_half_integer_exponent (v := 1 + -1 * c ^ 2 * x ^ 2) (e := (k1 : 𝕜) + -1 * 1 * 2⁻¹) (r := I.root (1 + -1 * c ^ 2 * x ^ 2) 2 * ((-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹))) (k1 - 1) (L.root_pow _ _ ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H6)))) hn3)
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜) + -1 * 1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.2) H4 (by ring)
  refine ⟨⟨hp4.1, ⟨hp5.1, H6⟩, H7⟩, ⟨⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, hp2.1, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, fun _ => FunctionHasDerivativeAt.arccos ic H6 hn4 rfl⟩, ?_⟩
  have hs1 := L.root_sq (1 + -1 * c ^ 2 * x ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H6))))
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k1 * (c * x + 1) ^ k1 * (c * x - 1) ^ k1 * d ^ k1 * b * c)) / (2 * (k1 : 𝕜) * I.root (1 + -1 * c ^ 2 * x ^ 2) 2 * (c * x - 1) * (c * x + 1))) hs1 ?_
  have hx1 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : I.root (1 + -1 * c ^ 2 * x ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H6))) hn3)
  have hn5 : c * x - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize (-1 : 𝕜) ^ k1 = X1 at *
  generalize d ^ k1 = X2 at *
  generalize (c * x - 1) ^ k1 = X3 at *
  generalize (c * x + 1) ^ k1 = X4 at *
  generalize I.root (1 + -1 * c ^ 2 * x ^ 2) 2 = X5 at *
  generalize I.fn .arccos (c * x) = X6 at *
  generalize eD1 : c * x - 1 = D1 at *
  generalize eD2 : c * x + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction_holds_real : rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.HoldsForAllExponents .real := rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction_holds_complex : rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.HoldsForAllExponents .complex := rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction_holds_of_laws InterpretationLaws.complex .complex

end

end
end OSR.Rubi
