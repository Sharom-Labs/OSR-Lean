module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules003To034
public import OSR.Rubi.Chapter07.Section07_01_03.StatedRules002To017
public import OSR.Toolkit.General
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.String.Basic
import OSR.IntegrationFindings
import OSR.Rubi.Chapter05.Section05_01.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseSine
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:13"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .sec (.var "x"))))]
  substs := [("I1", (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.var "c") (.var "d")) (.int 0)]
  priority := 19340
  description := "RUBI 5.1.3 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:13" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#13"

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
theorem rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  apply substitutionHolds_of_chain_rule_pointwise DerivativeLaws.real rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate.body (rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate.integrals[0]!).2 (rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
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
    ruleSimp [rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hw
    clear * - hw
    tauto)
  have rad := one_sub_sq_mul_sq_pos bound
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have co := Real.cos_arcsin (env "c"*t)
  rw [sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg] at co
  have si := Real.sin_arcsin bound.1.le bound.2.le
  have hh := hF.self_of_nhds
  ruleSimp [rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hd : env "d"≠0 := by intro hz; simp [hz] at he; tauto
  have hc : env "c"≠0 := by intro hz; simp [hz] at he; tauto
  have fac : env "d"+env "e"*t^2 = env "d"*(1+ -((env "c")^2*t^2)) := by rw [he]; ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, co, si, Real.tan_eq_sin_div_cos]
  case refine_6 =>
    rw [fac]
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at r0 r2 ⊢
    rw [← r2]
    finishField
  all_goals basicGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .csc (.var "x"))))]
  substs := [("I1", (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.var "c") (.var "d")) (.int 0)]
  priority := 19087
  description := "RUBI 5.1.3 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:14" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#14"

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
theorem rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  apply substitutionHolds_of_chain_rule_pointwise DerivativeLaws.real rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate.body (rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate.integrals[0]!).2 (rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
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
    ruleSimp [rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hw
    clear * - hw
    tauto)
  have rad := one_sub_sq_mul_sq_pos bound
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have co := Real.sin_arccos (env "c"*t)
  rw [sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg] at co
  have si := Real.cos_arccos bound.1.le bound.2.le
  have hh := hF.self_of_nhds
  ruleSimp [rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hd : env "d"≠0 := by intro hz; simp [hz] at he; tauto
  have hc : env "c"≠0 := by intro hz; simp [hz] at he; tauto
  have fac : env "d"+env "e"*t^2 = env "d"*(1+ -((env "c")^2*t^2)) := by rw [he]; ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, co, si, Real.tan_eq_sin_div_cos]
  case refine_6 =>
    rw [fac]
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at r0 r2 ⊢
    rw [← r2]
    finishField
  all_goals basicGuard

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem Section05_01_03.arcsin_sqrt_reduction_applies_at_zero :
    (∀ g∈rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" u) rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" 0) rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]

theorem Section05_01_03.arccos_sqrt_reduction_applies_at_zero :
    (∀ g∈rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" u) rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" 0) rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary];positivity

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem Section05_01_03.false_of_arcsin_lower_power_residual_defined (env:String→ℝ) (t w:ℝ)
    (F:Defined FieldInterpretation.real (Function.update env "x" t) rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body)
    (H:Defined FieldInterpretation.real (Function.update env "x" w) rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals[1]!.2) : False := by
  norm_num [rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+-(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.false_of_int_and_half_shift_int ha (Or.inr hb)

theorem Section05_01_03.arcsin_power_lowering_reduction_applies_at_zero :
    (∀ g∈rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" u) rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" 0) rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_not_holds_real_integer_exponents : ¬ rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) 0 Section05_01_03.arcsin_power_lowering_reduction_applies_at_zero.1 Section05_01_03.arcsin_power_lowering_reduction_applies_at_zero.2.1
  exact ⟨rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals[1]!, by simp [rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction],Section05_01_03.false_of_arcsin_lower_power_residual_defined _ 0 0 Section05_01_03.arcsin_power_lowering_reduction_applies_at_zero.2.1.self_of_nhds⟩

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem Section05_01_03.false_of_arccos_lower_power_residual_defined (env:String→ℝ) (t w:ℝ)
    (F:Defined FieldInterpretation.real (Function.update env "x" t) rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body)
    (H:Defined FieldInterpretation.real (Function.update env "x" w) rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals[1]!.2) : False := by
  norm_num [rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+-(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.false_of_int_and_half_shift_int ha (Or.inr hb)

theorem Section05_01_03.arccos_power_lowering_reduction_applies_at_zero :
    (∀ g∈rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" u) rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" 0) rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary];positivity

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_not_holds_real_integer_exponents : ¬ rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.result rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) 0 Section05_01_03.arccos_power_lowering_reduction_applies_at_zero.1 Section05_01_03.arccos_power_lowering_reduction_applies_at_zero.2.1
  exact ⟨rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals[1]!, by simp [rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction],Section05_01_03.false_of_arccos_lower_power_residual_defined _ 0 0 Section05_01_03.arccos_power_lowering_reduction_applies_at_zero.2.1.self_of_nhds⟩

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem Section05_01_03.false_of_arcsin_raise_power_residual_defined (env:String→ℝ) (t w:ℝ)
    (F:Defined FieldInterpretation.real (Function.update env "x" t) rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body)
    (H:Defined FieldInterpretation.real (Function.update env "x" w) rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals[1]!.2) : False := by
  norm_num [rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.false_of_int_and_half_shift_int ha (Or.inl hb)

theorem Section05_01_03.arcsin_power_raising_reduction_applies_at_zero :
    (∀ g∈rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true) "x" u) rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true) "x" 0) rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_not_holds_real_integer_exponents : ¬ rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true) 0 Section05_01_03.arcsin_power_raising_reduction_applies_at_zero.1 Section05_01_03.arcsin_power_raising_reduction_applies_at_zero.2.1
  exact ⟨rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals[1]!, by simp [rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction],Section05_01_03.false_of_arcsin_raise_power_residual_defined _ 0 0 Section05_01_03.arcsin_power_raising_reduction_applies_at_zero.2.1.self_of_nhds⟩

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem Section05_01_03.false_of_arccos_raise_power_residual_defined (env:String→ℝ) (t w:ℝ)
    (F:Defined FieldInterpretation.real (Function.update env "x" t) rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body)
    (H:Defined FieldInterpretation.real (Function.update env "x" w) rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals[1]!.2) : False := by
  norm_num [rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.false_of_int_and_half_shift_int ha (Or.inl hb)

theorem Section05_01_03.arccos_power_raising_reduction_applies_at_zero :
    (∀ g∈rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true) "x" u) rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true) "x" 0) rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary];positivity

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_not_holds_real_integer_exponents : ¬ rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.result rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true) 0 Section05_01_03.arccos_power_raising_reduction_applies_at_zero.1 Section05_01_03.arccos_power_raising_reduction_applies_at_zero.2.1
  exact ⟨rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals[1]!, by simp [rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction],Section05_01_03.false_of_arccos_raise_power_residual_defined _ 0 0 Section05_01_03.arccos_power_raising_reduction_applies_at_zero.2.1.self_of_nhds⟩

theorem Section05_01_03.arcsinh_sqrt_reduction_applies_at_zero :
    (∀ g∈rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary true false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary true false) "x" u) rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary true false) "x" 0) rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary,lo.le,hi.le,az,nz,hypnz,sq_nonneg];positivity
  · norm_num [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_real_integer_exponents : rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.body rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.result rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.integrals
  intro env gs t source
  have g0:=gs _ (show rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions[0]! ∈ rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions by simp [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction])
  have g1:=gs _ (show rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions[1]! ∈ rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions by simp [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction])
  norm_num [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g0 g1
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  have E : env "e"=env "d"*(-(env "c")^2) := by linarith
  have bounds := Section05_01.strict_bounds_of_eventually_bounds (env "c") t (by
    filter_upwards [source] with z hz
    norm_num [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,hn] at hz
    tauto)
  have pos : 0<1+(-(env "c")^2)*t^2 := by nlinarith [mul_pos (by linarith[bounds.1]:0<1+env "c"*t) (by linarith[bounds.2]:0<1-env "c"*t)]
  have hs:=source.self_of_nhds
  norm_num [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,hn] at hs
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤env "d" := by
    have H:0≤env "d"*(1+(-(env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := Toolkit.sqrt_quadratic_eq_sqrt_mul_sqrt_one_add _ _ _ hd E
  let R : ℝ→ℝ := fun z=> Real.sqrt (1+(-(env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arcsin (env "c"*z))^j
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
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega
    simp only [neg_mul] at good rpos
    rcases hl with rfl | rfl <;> norm_num [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,hn,hj,jn,j1,good.le,good.ne',rpos.ne'] at hz ⊢ <;> grind
  · filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    simp only [neg_mul] at good rpos
    norm_num [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,hn,assignmentWithIntegralValues,jn,good.le,good.ne',rpos.ne'] at hz ⊢ ; grind
  · have sr:=slopes _ (show rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.integrals[0]!∈rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.integrals by simp [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction])
    have ss:=slopes _ (show rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.integrals[1]!∈rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.integrals by simp [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction])
    norm_num [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,hn,hj,assignmentWithIntegralValues] at sr ss ⊢
    have result := Toolkit.hasDerivAt_sqrt_mul_power_by_parts R P (Φ "I1") (Φ "I2") (Real.sqrt (env "d")) (-(env "c")^2) ((env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arcsin (env "c"*t))^(j-1)) t rt (Real.sq_sqrt pos.le) (Toolkit.hasDerivAt_sqrt_one_add_mul_sq _ t pos) pD
      (by simpa only [sub_eq_add_neg] using sr)
      (by simpa only [P,R,neg_mul,div_eq_mul_inv] using ss)
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg] with z hz
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [R,P]
    rw [rq z]
    simp only [neg_mul,sub_eq_add_neg] at hz nz ⊢
    generalize Real.sqrt (1 + -((env "c")^2*z^2))=S at nz ⊢
    field_simp [nz]

theorem rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_real_integer_exponents : rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.result rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals
  intro env gs t source
  have g0:=gs _ (show rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions[0]! ∈ rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions by simp [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
  have g1:=gs _ (show rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions[1]! ∈ rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions by simp [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
  norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g0 g1
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  have E : env "e"=env "d"*(-(env "c")^2) := by linarith
  have bounds := Section05_01.strict_bounds_of_eventually_bounds (env "c") t (by
    filter_upwards [source] with z hz
    norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hn] at hz
    tauto)
  have pos : 0<1+(-(env "c")^2)*t^2 := by nlinarith [mul_pos (by linarith[bounds.1]:0<1+env "c"*t) (by linarith[bounds.2]:0<1-env "c"*t)]
  have hs:=source.self_of_nhds
  norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hn] at hs
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤env "d" := by
    have H:0≤env "d"*(1+(-(env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := Toolkit.sqrt_quadratic_eq_sqrt_mul_sqrt_one_add _ _ _ hd E
  let R : ℝ→ℝ := fun z=> Real.sqrt (1+(-(env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arccos (env "c"*z))^j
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
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega
    simp only [neg_mul] at good rpos
    rcases hl with rfl | rfl <;> norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hn,hj,jn,j1,good.le,good.ne',rpos.ne'] at hz ⊢ <;> grind
  · filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    simp only [neg_mul] at good rpos
    norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hn,assignmentWithIntegralValues,jn,good.le,good.ne',rpos.ne'] at hz ⊢ ; grind
  · have sr:=slopes _ (show rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals[0]!∈rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals by simp [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
    have ss:=slopes _ (show rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals[1]!∈rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals by simp [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
    norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hn,hj,assignmentWithIntegralValues] at sr ss ⊢
    have result := Toolkit.hasDerivAt_sqrt_mul_power_by_parts R P (Φ "I1") (Φ "I2") (Real.sqrt (env "d")) (-(env "c")^2) (-(env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arccos (env "c"*t))^(j-1)) t rt (Real.sq_sqrt pos.le) (Toolkit.hasDerivAt_sqrt_one_add_mul_sq _ t pos) pD
      (by simpa only [sub_eq_add_neg] using sr)
      (by simpa only [P,R,neg_mul,div_eq_mul_inv] using ss)
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg] with z hz
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [R,P]
    rw [rq z]
    simp only [neg_mul,sub_eq_add_neg] at hz nz ⊢
    generalize Real.sqrt (1 + -((env "c")^2*z^2))=S at nz ⊢
    field_simp [nz]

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
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

theorem Section05_01_03.intValue_neg_one_add_neg_one : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12339
  description := "RUBI 5.1.3 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:3" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#3"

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
attribute [local simp] _root_.OSR.Rubi.Section05_01_03.intValue_neg_one_add_neg_one

set_option maxHeartbeats 1400000 in
theorem rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate.Holds .real := by
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate.body rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate.result ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g2
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', en] at hw
    clear * - hw
    tauto)
  have hrad := one_sub_sq_mul_sq_pos hh
  have hsr := Real.sqrt_pos.2 hrad
  have hsr0 := hsr.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have hDom := hF.self_of_nhds
  invSimp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hR : 0 < (env "d"+env "e"*t^2) := by grind -ring
  have hR0 := (Real.sqrt_pos.2 hR).ne'
  have hRsq := Real.sq_sqrt hR.le
  have hB : kn<0 → (env "a"+env "b"*Real.arcsin (env "c"*t)) ≠0 := by assumption
  refine ⟨?_,?_,?_⟩
  all_goals invSimp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', en]
  case refine_3 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hB]
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))^kn=U
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))=V
    generalize (Real.sqrt (env "d"+env "e"*t^2))=D at hR0 hRsq ⊢
    generalize (Real.sqrt (1+ -((env "c")^2*t^2)))=R at hsr0 hsq ⊢
    field_simp [*]
    have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
    rw [heq] at hRsq ⊢
    ring_nf
    simp only [hRsq, hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

theorem Section05_01_03.intValue_neg_one_add_neg_one_in_section_05_01_03 : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12329
  description := "RUBI 5.1.3 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:4" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#4"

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
attribute [local simp] _root_.OSR.Rubi.Section05_01_03.intValue_neg_one_add_neg_one_in_section_05_01_03

set_option maxHeartbeats 1400000 in
theorem rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.Holds .real := by
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.body rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.result ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g2
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', en] at hw
    clear * - hw
    tauto)
  have hrad := one_sub_sq_mul_sq_pos hh
  have hsr := Real.sqrt_pos.2 hrad
  have hsr0 := hsr.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have hDom := hF.self_of_nhds
  invSimp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hR : 0 < (env "d"+env "e"*t^2) := by grind -ring
  have hR0 := (Real.sqrt_pos.2 hR).ne'
  have hRsq := Real.sq_sqrt hR.le
  have hB : kn<0 → (env "a"+env "b"*Real.arccos (env "c"*t)) ≠0 := by assumption
  refine ⟨?_,?_,?_⟩
  all_goals invSimp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', en]
  case refine_3 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hB]
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^kn=U
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))=V
    generalize (Real.sqrt (env "d"+env "e"*t^2))=D at hR0 hRsq ⊢
    generalize (Real.sqrt (1+ -((env "c")^2*t^2)))=R at hsr0 hsq ⊢
    field_simp [*]
    have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
    rw [heq] at hRsq ⊢
    ring_nf
    simp only [hRsq, hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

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

/-- 5.1.3 #9: lowering `n` by 1. -/
theorem rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction.conditions
      rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction.body rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction.result
      rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hban := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hba (fun x => by ring)
  have hbar5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbar52 := ic.root_sq _ hbar5.self_of_nhds
  have hbas5u0 := ic.radicand_ne_zero_of_root_ne_zero hbar5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5.self_of_nhds)
  have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsin (c * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  have hdi3 : ∀ᶠ x in 𝓝 t, ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas50 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbd0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind))).fun_add (((((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbar5.self_of_nhds hbas5u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbc.self_of_nhds hbd0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv (by grind))).const_mul _).fun_mul h1).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n / (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbar5 hbas5 hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z3 = z2 at *
  have hbe_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbe0
  field_simp
  subst hz2
  grind

theorem rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction_holds_real : rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .real :=
  rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real HalfIntegerPowerLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction_holds_complex : rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .complex :=
  rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex
    InverseFunctionDerivativeLaws.complex StrictOrderLaws.complex

/-- 5.1.3 #10: lowering `n` by 1. -/
theorem rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction.conditions
      rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction.body rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction.result
      rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hban := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hba.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbar5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbar52 := ic.root_sq _ hbar5.self_of_nhds
  have hbas5u0 := ic.radicand_ne_zero_of_root_ne_zero hbar5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5.self_of_nhds)
  have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  have hdi3 : ∀ᶠ x in 𝓝 t, ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas50 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbd0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind))).fun_add ((((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbar5.self_of_nhds hbas5u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbc.self_of_nhds hbd0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv (by grind))).const_mul _).fun_mul h1)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbar5 hbas5 hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z3 = z2 at *
  have hbe_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbe0
  field_simp
  subst hz2
  grind

theorem rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction_holds_real : rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .real :=
  rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real HalfIntegerPowerLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction_holds_complex : rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .complex :=
  rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex
    InverseFunctionDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.3 #3: closed form. -/
theorem rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions
      rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate.body rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hban := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hba (fun x => by ring)
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbdu0 := ic.radicand_ne_zero_of_root_ne_zero hbc.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds)
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne_zero_of_root_ne_zero hbar4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsin (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbar4.self_of_nhds hbas4u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbdu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbd0)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas40 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n * (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbar4 hbas4 hd1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz2 : a + b * z3 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real : rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_complex : rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 5.1.3 #4: closed form. -/
theorem rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions
      rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.body rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hban := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hba.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbdu0 := ic.radicand_ne_zero_of_root_ne_zero hbc.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds)
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne_zero_of_root_ne_zero hbar4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbar4.self_of_nhds hbas4u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbdu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbd0)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas40 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).fun_neg).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n * (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbar4 hbas4 hd1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz2 : a + b * z3 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real : rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_complex : rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 5.1.3 #9: splitting into two integrals. -/
theorem rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions
      rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.body rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.result
      rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsin (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hba2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v))
    hbc.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2)))
    hbb.self_of_nhds hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbbr3.self_of_nhds hbbs3u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_inv hbbs30)).const_mul _).fun_mul h1).fun_neg)).fun_add
    ((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hba.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_inv
    hbbs30)).const_mul _).fun_mul h2)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n / (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbbr3 hbbs3 hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z3 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_real : rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.HoldsForAllExponents .real :=
  rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_complex : rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.HoldsForAllExponents .complex :=
  rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

/-- 5.1.3 #10: splitting into two integrals. -/
theorem rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions
      rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.result
      rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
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
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hba2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v))
    hbc.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2)))
    hbb.self_of_nhds hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbbr3.self_of_nhds hbbs3u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_inv hbbs30)).const_mul _).fun_mul h1)).fun_add
    ((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hba.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_inv
    hbbs30)).const_mul _).fun_mul h2)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbbr3 hbbs3 hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z3 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_real : rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .real :=
  rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_complex : rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .complex :=
  rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.3 #19: rewriting as another integral. -/
theorem rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.conditions
      rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.body rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.result
      rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, -, -⟩ := hcs
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2)) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_real : rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .real :=
  rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_complex : rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .complex :=
  rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.3 #20: rewriting as another integral. -/
theorem rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.conditions
      rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.body rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.result
      rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, -, -⟩ := hcs
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_real : rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .real :=
  rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_complex : rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .complex :=
  rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.3 #21: rewriting as the same integral. -/
theorem rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.conditions
      rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.body rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.result
      rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated_holds_real : rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.HoldsForAllExponents .real :=
  rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated_holds_complex : rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.HoldsForAllExponents .complex :=
  rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm_holds_complex : rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm, rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm_holds_real : rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm, rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm, rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_03Rule005PowerOfLinearInArcsinOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm_holds_complex : rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm, rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm_holds_real : rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm, rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm, rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents
