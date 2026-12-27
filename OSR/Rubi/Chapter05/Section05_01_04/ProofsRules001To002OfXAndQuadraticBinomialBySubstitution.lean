module

public import OSR.Calculus
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Data.String.Basic
import OSR.FractionalPower.Semantics
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.Substitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseSine
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.SummandsAndFactors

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

end OSR.Rubi
