module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules005To024
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseTangent
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19028
  description := "RUBI 5.3.2 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:5" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#5"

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
theorem rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.Holds .real := by
  apply substitutionHolds_of_chain_rule_pointwise DerivativeLaws.real rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.body (rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.integrals[0]!).2 (rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g2
  have hnn : kn ≠ 0 := by exact_mod_cast g2
  have hh := hF.self_of_nhds
  ruleSimp
    [rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, ep, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, ep, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin]
  case refine_6 =>
    rw [zpow_eq_zpow_pred_mul_self (x:=t) (k:=kn) (fun _ => by assumption)]
    finishField
  all_goals basicGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19668
  description := "RUBI 5.3.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:6" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#6"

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
theorem rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.Holds .real := by
  apply substitutionHolds_of_chain_rule_pointwise DerivativeLaws.real rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.body (rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.integrals[0]!).2 (rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g2
  have hnn : kn ≠ 0 := by exact_mod_cast g2
  have hh := hF.self_of_nhds
  ruleSimp
    [rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, ep, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, ep, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin]
  case refine_6 =>
    rw [zpow_eq_zpow_pred_mul_self (x:=t) (k:=kn) (fun _ => by assumption)]
    finishField
  all_goals basicGuard

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K) (E : String → K)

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

theorem Section05_03_02.intValue_neg_one_add_neg_one : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.pow (.var "d") (.var "n")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9616
  description := "RUBI 5.3.2 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:15" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#15"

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
attribute [local simp] _root_.OSR.Rubi.Section05_03_02.intValue_neg_one_add_neg_one

set_option maxHeartbeats 1400000 in
theorem rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate.body (leftSummandOrSelf rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate.result)
    ((rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate.integrals[0]!).2) (leftFactorOfRightSummandOrOne rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g2
  have hDom := hF.self_of_nhds
  invSimp [rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hN2 : intValue? (2*(kn:ℝ))=some (2*kn) := (intValue?_eq_some_iff _ _).2 (by push_cast; ring)
  have hMN : intValue? ((km:ℝ)+(kn:ℝ))=some (km+kn) := (intValue?_eq_some_iff _ _).2 (by push_cast; ring)
  have hd : env "d" ≠ 0 := by assumption
  have hdN := zpow_ne_zero kn hd
  have hTm : km<0 → t≠0 := by intro h; tauto
  have hTn : kn<0 → t≠0 := by assumption
  have hL : km<0 → env "d"*t≠0 := fun h => mul_ne_zero hd (hTm h)
  have hTS : km+kn<0 → env "d"≠0 ∧ t≠0 := by
    intro h
    refine ⟨hd,?_⟩
    by_cases hm : km<0
    · exact hTm hm
    · exact hTn (by omega)
  have hplus : (1:ℝ) + (env "c")^2*(t^kn)^2 ≠ 0 := by positivity
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en, hN2, hMN, Toolkit.real_zpow_two_mul]
  case refine_6 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hL, mul_zpow_add_eq (env "d") t km kn hd hTm hTn]
    generalize (env "d"*t)^km=P
    by_cases hn0 : kn=0
    · subst kn
      simp
      field_simp [*]
    · have hw : t^kn=t^(kn-1)*t := zpow_eq_zpow_pred_mul_self (by intro h; exact hTn (by omega))
      rw [hw]
      generalize t^(kn-1)=W
      generalize (env "d")^kn=D at hdN ⊢
      have hq : 1 + env "c"^2*(W*t)^2 ≠ 0 := by positivity
      have hq' : 1 + (env "c"*(W*t))^2 ≠ 0 := by positivity
      field_simp [*]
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

theorem Section05_03_02.intValue_neg_one_add_neg_one_in_section_05_03_02 : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.app2 .mul (.pow (.var "d") (.var "n")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15604
  description := "RUBI 5.3.2 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:16" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#16"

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
attribute [local simp] _root_.OSR.Rubi.Section05_03_02.intValue_neg_one_add_neg_one_in_section_05_03_02

set_option maxHeartbeats 1400000 in
theorem rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.body (leftSummandOrSelf rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.result)
    ((rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.integrals[0]!).2) (leftFactorOfRightSummandOrOne rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g2
  have hDom := hF.self_of_nhds
  invSimp [rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hN2 : intValue? (2*(kn:ℝ))=some (2*kn) := (intValue?_eq_some_iff _ _).2 (by push_cast; ring)
  have hMN : intValue? ((km:ℝ)+(kn:ℝ))=some (km+kn) := (intValue?_eq_some_iff _ _).2 (by push_cast; ring)
  have hd : env "d" ≠ 0 := by assumption
  have hdN := zpow_ne_zero kn hd
  have hTm : km<0 → t≠0 := by intro h; tauto
  have hTn : kn<0 → t≠0 := by intro h; tauto
  have hL : km<0 → env "d"*t≠0 := fun h => mul_ne_zero hd (hTm h)
  have hTS : km+kn<0 → env "d"≠0 ∧ t≠0 := by
    intro h
    refine ⟨hd,?_⟩
    by_cases hm : km<0
    · exact hTm hm
    · exact hTn (by omega)
  have hplus : (1:ℝ) + (env "c")^2*(t^kn)^2 ≠ 0 := by positivity
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en, hN2, hMN, Toolkit.real_zpow_two_mul]
  case refine_6 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hL, mul_zpow_add_eq (env "d") t km kn hd hTm hTn]
    generalize (env "d"*t)^km=P
    by_cases hn0 : kn=0
    · subst kn
      simp
      field_simp [*]
    · have hw : t^kn=t^(kn-1)*t := zpow_eq_zpow_pred_mul_self (by intro h; exact hTn (by omega))
      rw [hw]
      have ht0 : t≠0 := by
        intro hz
        subst t
        simp [zero_zpow _ hn0] at *
      have hW0 := zpow_ne_zero (kn-1) ht0
      generalize t^(kn-1)=W at hW0 ⊢
      generalize (env "d")^kn=D at hdN ⊢
      have hq : 1 + env "c"^2*(W*t)^2 ≠ 0 := by positivity
      have hq' : 1 + (env "c"*(W*t))^2 ≠ 0 := by positivity
      have hc : env "c"≠0 := by assumption
      have hqInv : 1 + ((W*t)⁻¹*(env "c")⁻¹)^2 ≠ 0 := by positivity
      field_simp [*]
      ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting with non-degeneracy conditions (numerically checked) -/
def rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1)))) (.int (-1)))))) (.var "p"))))]
  independent := ["a", "b", "c", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "c") (.int 0)]
  priority := 15625
  description := "RUBI 5.3.2 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:13" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#13"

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_real_integer_exponents : rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.conditions rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.body
    rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.result rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hneg : env "n" < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hpos : 1 < env "p" := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkm] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn, hkm] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (n : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk1 : 1 < k := by
    have : (1 : ℝ) < k := hp ▸ hpos
    exact_mod_cast this
  have hn0 : n < 0 := by rw [hn] at hneg; exact_mod_cast hneg
  have hk0 : ¬ k < 0 := by omega
  have ivn : intValue? (-env "n") = some (-n) := (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.body → w ≠ 0 := by
    intro w h
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn, hk0, hn0, hkm] at h
    tauto
  have hEq : ∀ w, eval FieldInterpretation.real (Function.update env "x" w) rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.body =
      eval FieldInterpretation.real (Function.update env "x" w) (rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals.head!.2) := by
    intro w
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, eval, FieldInterpretation.real, hkp, hkn, ivn, Toolkit.intValue_real_neg_one, hkm]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw0 := hD w hw
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn, hk0, hn0, hkm] at hw
    simp [Defined, eval, FieldInterpretation.real, hkp, ivn, Toolkit.intValue_real_neg_one, hk0, hw0, hcz, zpow_ne_zero n hw0, hkm]
  · filter_upwards with w
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined]
  · simp only [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.result) = Φ "I1" := by
      funext w
      simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    convert hΦ using 1
    simpa [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate] using hEq t

theorem rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.conditions rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.body
    rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.result rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hneg : (env "n").re < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    exact h.2
  have hpos : 1 < (env "p").re := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    exact h.2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, hkm] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, hkn, hkm] at h
  have hp : env "p" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (n : ℂ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk1 : 1 < k := by
    rw [hp] at hpos
    have : (1 : ℝ) < k := by simpa using hpos
    exact_mod_cast this
  have hn0 : n < 0 := by
    rw [hn] at hneg
    have : (n : ℝ) < 0 := by simpa using hneg
    exact_mod_cast this
  have hk0 : ¬ k < 0 := by omega
  have ivn : intValue? (-env "n") = some (-n) := (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.body →
      w ≠ 0 := by
    intro w h
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, hkn, hk0, hn0, hkm] at h
    tauto
  have hEq : ∀ w, eval FieldInterpretation.complex (Function.update env "x" w) rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.body =
      eval FieldInterpretation.complex (Function.update env "x" w) (rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals.head!.2) := by
    intro w
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, eval, FieldInterpretation.complex, hkp, hkn, ivn, Toolkit.intValue_complex_neg_one, hkm]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw0 := hD w hw
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, hkn, hk0, hn0, hkm] at hw
    simp [Defined, eval, FieldInterpretation.complex, hkp, ivn, Toolkit.intValue_complex_neg_one, hk0, hw0, hcz, zpow_ne_zero n hw0, hkm]
    exact hw.2.2
  · filter_upwards with w
    simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined]
  · simp only [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.result) = Φ "I1" := by
      funext w
      simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    convert hΦ using 1
    simpa [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate] using hEq t

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.2 #13: rewriting as another integral. -/
theorem rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.conditions
      rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.body rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.result
      rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : P.pow x (-n) = (P.pow x (n))⁻¹ := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, n = k := hcs.2.2.1.imp fun k hk => (I.toInt?_eq _ _).1 hk
    rw [hk, show -(k : 𝕜) = ((-k : ℤ) : 𝕜) by push_cast; ring, K.pow_int, K.pow_int, zpow_neg]
  simp only [hr1] at hF ⊢
  have hr2 (x : 𝕜) : ((P.pow x (n))⁻¹ * (c)⁻¹)⁻¹ = (c * P.pow x (n)) := by
    rw [mul_inv, inv_inv, inv_inv]; ring
  simp only [hr2] at hF ⊢
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n) ^ 2 = 0 ∨ P.powDefined (1 + (c * P.pow x n) ^ 2)
    (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (-n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (-1) (0) (0) (-n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬(P.pow x (n))⁻¹ = 0 ∧ ¬(c)⁻¹ = 0 ∨ P.powDefined ((P.pow x n)⁻¹ * c⁻¹)
    (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rfl

theorem rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_real : rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 5.3.2 #15: rewriting as another integral. -/
theorem rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate.conditions
      rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate.body rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate.result
      rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, hn1, hn2, hn3⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n) ^ 2 = 0 ∨ P.powDefined (1 + (c * P.pow x n) ^ 2)
    (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) n :=
    hba.mono fun x h => K.defined_of_toInt?_of_ne_zero (K.ne_zero _ _ h) hi1
  have hbi0 := hba0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + n) :=
    (hba.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 d :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base d t n hmi hbi.self_of_nhds hbb.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hg1 : ¬P.pow (d) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + c ^ 2 * P.pow x (2 * n) = 0 ∨ P.powDefined
    (1 + c ^ 2 * P.pow x (2 * n)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci, hbi] with x hba hbb hbc hbci hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have hbi0 := K.ne_zero _ _ hbi
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n)
    (atc.arctan _ hbc.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (d * t) (m + n) = P.pow (d * t) m * P.pow (d * t) n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hba hbb hbc hbci hbi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.arctan (c * P.pow t n) = z1 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) (m + n) = W2 at *
  generalize P.pow (d * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  generalize P.pow d n = W6 at *
  have hfa1 : 1 + (c * W5) ^ 2 = 1 + c ^ 2 * W5 ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * W5 ^ 2 = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate_holds_real : rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real PowerAlgebraLaws.real

/-- 5.3.2 #16: rewriting as another integral. -/
theorem rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.conditions
      rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.body rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.result
      rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hn1, hn2, hn3⟩ := hcs
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n)⁻¹ ^ 2 = 0 ∨ P.powDefined
    (1 + (c * P.pow x n)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) n :=
    hba.mono fun x h => K.defined_of_toInt?_of_ne_zero (K.ne_zero _ _ h) hi1
  have hbi0 := hba0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + n) :=
    (hba.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 d :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base d t n hmi hbi.self_of_nhds hbb.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hg1 : ¬P.pow (d) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + c ^ 2 * P.pow x (2 * n) = 0 ∨ P.powDefined
    (1 + c ^ 2 * P.pow x (2 * n)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbdi, hbi] with x hba hbb hbc hbd hbdi hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi
    have hbi0 := K.ne_zero _ _ hbi
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_fun_comp (f := fun v => (c * P.pow v n)⁻¹)
    (atc.arctan _ hbd.self_of_nhds) (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (d * t) (m + n) = P.pow (d * t) m * P.pow (d * t) n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hba hbb hbc hbd hbdi hbi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.arctan ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) (m + n) = W2 at *
  generalize P.pow (d * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  generalize P.pow d n = W6 at *
  have hfa1 : 1 + (c * W5)⁻¹ ^ 2 = (1 + c ^ 2 * W5 ^ 2) * ((c * W5) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * W5 ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + c ^ 2 * W5 ^ 2 = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate_holds_real : rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real PowerAlgebraLaws.real

omit [CharZero 𝕜] in
/-- 5.3.2 #5: rewriting as another integral. -/
theorem rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.conditions
      rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.body rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.result
      rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.integrals rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n) ^ 2 = 0 ∨ P.powDefined (1 + (c * P.pow x n) ^ 2)
    (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), I.arctanDefined (c * x) :=
    ((hasDerivAt_id' (P.pow t n)).const_mul _).continuousAt.eventually
      (atc.nhds _ hbb.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.arctan (c * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * x) (atc.arctan _ hbb.self_of_nhds)
      ((hasDerivAt_id' (P.pow t n)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds ((al.ne_zero _ _ hba.self_of_nhds) : P.pow t n ≠ 0))
      fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hba hbb hbc hbd hbbi h1
  generalize P.pow (a + b * I.arctan (c * P.pow t n)) p = W1 at *
  generalize I.arctan (c * P.pow t n) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (c * W2) ^ 2 = 1 + c ^ 2 * W2 ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * W2 ^ 2 = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate_holds_real : rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

/-- 5.3.2 #6: rewriting as another integral. -/
theorem rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.conditions
      rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.body rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.result
      rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.integrals rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n)⁻¹ ^ 2 = 0 ∨ P.powDefined
    (1 + (c * P.pow x n)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), ¬c = 0 ∧ ¬x = 0 ∨ P.powDefined (c * x) (-1) :=
    Filter.Eventually.mono (Filter.Eventually.and (Filter.Eventually.of_forall fun _ => hbba0)
      (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0))) fun _ hw => Or.inl hw
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.arctanDefined ((c * x)⁻¹) :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind)).continuousAt.eventually
      (atc.nhds _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.arctan ((c * x)⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => (c * x)⁻¹) (atc.arctan _ hbc.self_of_nhds)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind))).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0)) fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbe hbci h1
  generalize P.pow (a + b * I.arctan ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.arctan ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (c * W2)⁻¹ ^ 2 = (1 + c ^ 2 * W2 ^ 2) * ((c * W2) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * W2 ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * W2 ^ 2 = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

theorem rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate_holds_real : rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.3.2 #19: rewriting as the same integral. -/
theorem rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated.conditions
      rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated.body rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated.result
      rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated_holds_real : rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated_holds_complex : rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi05_03_02Rule023XPowerTimesPowerOfLinearInArctanOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.3.2 #20: rewriting as the same integral. -/
theorem rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated.conditions
      rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated.body rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated.result
      rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated_holds_real : rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated_holds_complex : rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi05_03_02Rule024XPowerTimesPowerOfLinearInArccotOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.x rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.conditions rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.body rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.result
      rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.integrals rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 2) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution))))
    (.var rfl) (by decide))

theorem rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution .real :=
  rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution .complex :=
  rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.x rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.conditions rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.body rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.result
      rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.integrals rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 2) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)
    (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution .real :=
  rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution .complex :=
  rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_complex_integer_exponents : rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate) rfl []
    (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting, rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate]) (by simp)
    rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_real : rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate) rfl []
    (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting, rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate]) (by simp)
    rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_real_integer_exponents : rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate) rfl []
    (by simp [rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewriting, rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate]) (by simp)
    rubi05_03_02Rule015XPowerTimesPowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_real_integer_exponents

