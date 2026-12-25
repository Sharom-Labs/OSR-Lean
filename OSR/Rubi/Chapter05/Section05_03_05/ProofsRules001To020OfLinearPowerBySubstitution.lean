module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter05.Section05_03_05.StatedRules001To020
public import OSR.SymDeriv
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.HoldsIn I := by
  refine Toolkit.reduction_holds_of_constant_right_factor C rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.conditions Toolkit.powerMOfLinearEF (Toolkit.powerOfAPlusBTimesFunction .arctan "p" (Toolkit.linearExpression "c" "d"))
    (Toolkit.powerOfAPlusBTimesFunction .arctan "p" (.var "c")) (by decide) (by simp [Toolkit.powerMOfLinearEF, Toolkit.linearExpression, Defined, IsDifferentiable, Expr.varList, imp_iff_not_or, or_comm]) ?_
  intro env hc t
  have hd := hc (.eq (.var "d") (.int 0)) (by simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase])
  norm_num [Condition.Holds, Defined, eval] at hd
  simp [Toolkit.powerOfAPlusBTimesFunction, Toolkit.linearExpression, Defined, eval, hd]

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_real_integer_exponents : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.Holds .real :=
  rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_complex_integer_exponents : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.Holds .complex :=
  rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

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

theorem Section05_03_05.real_intValue_neg_one_sub_one : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15610
  description := "RUBI 5.3.5 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:8" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#8"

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
attribute [local simp] _root_.OSR.Rubi.Section05_03_05.real_intValue_neg_one_sub_one

set_option maxHeartbeats 1400000 in
theorem rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate.body (leftSummandOrSelf rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate.result)
    ((rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate.integrals[0]!).2) (leftFactorOfRightSummandOrOne rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em] at g4
  have hDom := hF.self_of_nhds
  invSimp [rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_03_05Rule008LinearPowerTimesPowerOfLinearInArccotOfLinearReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep]
  case refine_6 =>
    have hL : km<0 → (env "e"+env "f"*t)≠0 := by assumption
    rw [real_zpow_add_one_of_neg_imp_ne_zero hL]
    generalize (env "e"+env "f"*t)^km=P
    have hp : 0<kp := by exact_mod_cast g1
    have hB := zpow_eq_zpow_pred_mul_self (x:=env "a"+env "b"*Real.arctan ((env "c"+env "d"*t)⁻¹)) (k:=kp) (by omega)
    rw [hB]
    generalize (env "a"+env "b"*Real.arctan ((env "c"+env "d"*t)⁻¹))^(kp-1)=U
    generalize (env "a"+env "b"*Real.arctan ((env "c"+env "d"*t)⁻¹))=V
    generalize env "c"+env "d"*t=J at *
    have hJ : 1+J^2≠0 := by positivity
    have hJ' : 1+(J⁻¹)^2≠0 := by positivity
    field_simp [*]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.var "x")))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19026
  description := "RUBI 5.3.5 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:1" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#1"

/-- integration.rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19027
  description := "RUBI 5.3.5 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:10" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#10"

/-- integration.rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.var "x") (.int (-1)))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19666
  description := "RUBI 5.3.5 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:2" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#2"

/-- integration.rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.var "x")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19604
  description := "RUBI 5.3.5 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:5" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#5"

/-- integration.rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19346
  description := "RUBI 5.3.5 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:6" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#6"

/-- integration.rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 11891
  description := "RUBI 5.3.5 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:7" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#7"

/-- integration.rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.var "x")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19093
  description := "RUBI 5.3.5 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:9" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#9"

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- RUBI 5.3.5 #1: `x ↦ c + d x`. -/
theorem rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.conditions rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.result rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals
      rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.substs :=
  substitutionHolds_cPlusDTimesX (I := I) (rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) (fun env hcs => by
      simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate]))

theorem rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.Holds .real := rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- RUBI 5.3.5 #2: `x ↦ c + d x`. -/
theorem rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.result rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals
      rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.substs :=
  substitutionHolds_cPlusDTimesX (I := I) (rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) (fun env hcs => by
      simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate]))

theorem rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.Holds .real := rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- RUBI rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate: `x ↦ c + d x`, up to identities on 1 subterm. -/
theorem rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.conditions rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.result rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals
      rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.conditions, k.Holds I env) → env "d" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body (rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have hr0 := hcs (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)) (by simp [rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate])
      simp [Condition.Holds, Defined, eval] at hr0
      have e1 : rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "c" "d")] (rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1)))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))) := by rfl
      rw [e1, e2]
      apply defined_and_eval_subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        · simp [eval, Function.update, hm1]
          field_simp
          linear_combination (1) * hr0
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        simp [Defined, eval, hm1, hd])

theorem rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.Holds .real := rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- RUBI rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate: `x ↦ c + d x`, up to identities on 1 subterm. -/
theorem rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.result rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals
      rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions, k.Holds I env) → env "d" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body (rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have hr0 := hcs (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)) (by simp [rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate])
      simp [Condition.Holds, Defined, eval] at hr0
      have e1 : rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "c" "d")] (rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1)))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))) := by rfl
      rw [e1, e2]
      apply defined_and_eval_subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        · simp [eval, Function.update, hm1]
          field_simp
          linear_combination (1) * hr0
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        simp [Defined, eval, hm1, hd])

theorem rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.Holds .real := rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- RUBI rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate: `x ↦ c + d x`, up to identities on 1 subterm. -/
theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.conditions rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.result rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals
      rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.conditions, k.Holds I env) → env "d" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body (rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have e1 : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "c" "d")] (rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1))))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))) := by rfl
      rw [e1, e2]
      apply defined_and_eval_subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        · simp [eval, Function.update, hm1]
          field_simp
          first
          | ring
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        simp [Defined, eval, hm1, hd])

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.Holds .real := rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- RUBI rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate: `x ↦ c + d x`, up to identities on 1 subterm. -/
theorem rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.result rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals
      rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions, k.Holds I env) → env "d" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body (rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have e1 : rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "c" "d")] (rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1))))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))) := by rfl
      rw [e1, e2]
      apply defined_and_eval_subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        · simp [eval, Function.update, hm1]
          field_simp
          first
          | ring
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        simp [Defined, eval, hm1, hd])

theorem rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.Holds .real := rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option maxHeartbeats 3000000 in
/-- RUBI rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate.conditions rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate.body rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate.result rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have hn4 : FieldInterpretation.real.toInt? (4 : ℝ) = some 4 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 4
  have hn5 : FieldInterpretation.real.toInt? (5 : ℝ) = some 5 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 5
  have hn6 : FieldInterpretation.real.toInt? (6 : ℝ) = some 6 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 6
  have hn7 : FieldInterpretation.real.toInt? (7 : ℝ) = some 7 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 7
  have hn8 : FieldInterpretation.real.toInt? (8 : ℝ) = some 8 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 8
  have hmm3 : FieldInterpretation.real.toInt? (-3 : ℝ) = some (-3) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-3)
  have hmm4 : FieldInterpretation.real.toInt? (-4 : ℝ) = some (-4) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-4)
  have hmm5 : FieldInterpretation.real.toInt? (-5 : ℝ) = some (-5) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-5)
  have hmm6 : FieldInterpretation.real.toInt? (-6 : ℝ) = some (-6) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-6)
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, FieldInterpretation.real.root z n = Real.sqrt z := fun _ _ => rfl
  have darctan : ∀ z : ℝ, FieldInterpretation.real.arctanDefined z ↔ True := fun _ => Iff.rfl
  have dsec : ∀ z : ℝ, FieldInterpretation.real.fnDefined .sec z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℝ, FieldInterpretation.real.fnDefined .csc z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℝ, FieldInterpretation.real.fnDefined .cot z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℝ, FieldInterpretation.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℝ, FieldInterpretation.real.fnDefined .tanh z ↔ True := fun _ => Iff.rfl
  have dsech : ∀ z : ℝ, FieldInterpretation.real.fnDefined .sech z ↔ True := fun _ => Iff.rfl
  have fsec : ∀ z : ℝ, FieldInterpretation.real.fn .sec z = 1 / Real.cos z := fun _ => rfl
  have fcsc : ∀ z : ℝ, FieldInterpretation.real.fn .csc z = 1 / Real.sin z := fun _ => rfl
  have fcot : ∀ z : ℝ, FieldInterpretation.real.fn .cot z = Real.cos z / Real.sin z := fun z => Real.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℝ, FieldInterpretation.real.fn .tanh z = Real.sinh z / Real.cosh z := fun z => Real.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℝ, FieldInterpretation.real.fn .sech z = 1 / Real.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℝ, FieldInterpretation.real.fn .csch z = 1 / Real.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℝ, FieldInterpretation.real.fn .sinh z = Real.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℝ, FieldInterpretation.real.fn .cosh z = Real.cosh z := fun _ => rfl
  have ftan : ∀ z : ℝ, FieldInterpretation.real.tan z = Real.sin z / Real.cos z := fun z => Real.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℝ, FieldInterpretation.real.sin z = Real.sin z := fun _ => rfl
  have fcos : ∀ z : ℝ, FieldInterpretation.real.cos z = Real.cos z := fun _ => rfl
  have fexp : ∀ z : ℝ, FieldInterpretation.real.exp z = Real.exp z := fun _ => rfl
  have drootD : ∀ z n : ℝ, FieldInterpretation.real.rootDefined z n ↔ intValue? n = some 2 ∧ 0 ≤ z := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have farcsin : ∀ z : ℝ, FieldInterpretation.real.fn .arcsin z = Real.arcsin z := fun _ => rfl
  have farccos : ∀ z : ℝ, FieldInterpretation.real.fn .arccos z = Real.arccos z := fun _ => rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [darctan, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm1 : FieldInterpretation.real.toInt? (-(km : ℝ) - 1) = some (-km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm1 : FieldInterpretation.real.toInt? (-(km : ℝ) + 1) = some (-km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm2 : FieldInterpretation.real.toInt? (-(km : ℝ) - 2) = some (-km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm2 : FieldInterpretation.real.toInt? (-(km : ℝ) + 2) = some (-km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm3 : FieldInterpretation.real.toInt? (-(km : ℝ) - 3) = some (-km - 3) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm3 : FieldInterpretation.real.toInt? (-(km : ℝ) + 3) = some (-km + 3) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm2 : FieldInterpretation.real.toInt? ((2 : ℝ) * (km : ℝ)) = some (2 * km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm2 : FieldInterpretation.real.toInt? ((km : ℝ) * 2) = some (km * 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm3 : FieldInterpretation.real.toInt? ((3 : ℝ) * (km : ℝ)) = some (3 * km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm3 : FieldInterpretation.real.toInt? ((km : ℝ) * 3) = some (km * 3) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm4 : FieldInterpretation.real.toInt? ((4 : ℝ) * (km : ℝ)) = some (4 * km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm4 : FieldInterpretation.real.toInt? ((km : ℝ) * 4) = some (km * 4) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0m : FieldInterpretation.real.toInt? (-(km : ℝ)) = some (-km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.real.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.real.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.real.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.real.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkp : FieldInterpretation.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [darctan, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kp : ℝ)) = some (-1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-1 : ℝ)) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kp : ℝ)) = some (1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.real.toInt? ((kp : ℝ) + (1 : ℝ)) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kp : ℝ)) = some (-2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-2 : ℝ)) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kp : ℝ)) = some (2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.real.toInt? ((kp : ℝ) + (2 : ℝ)) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.real.toInt? ((kp : ℝ) - 1) = some (kp - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.real.toInt? ((kp : ℝ) - 2) = some (kp - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp1 : FieldInterpretation.real.toInt? (-(kp : ℝ) - 1) = some (-kp - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp1 : FieldInterpretation.real.toInt? (-(kp : ℝ) + 1) = some (-kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp2 : FieldInterpretation.real.toInt? (-(kp : ℝ) - 2) = some (-kp - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp2 : FieldInterpretation.real.toInt? (-(kp : ℝ) + 2) = some (-kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp3 : FieldInterpretation.real.toInt? (-(kp : ℝ) - 3) = some (-kp - 3) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp3 : FieldInterpretation.real.toInt? (-(kp : ℝ) + 3) = some (-kp + 3) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp2 : FieldInterpretation.real.toInt? ((2 : ℝ) * (kp : ℝ)) = some (2 * kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp2 : FieldInterpretation.real.toInt? ((kp : ℝ) * 2) = some (kp * 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp3 : FieldInterpretation.real.toInt? ((3 : ℝ) * (kp : ℝ)) = some (3 * kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp3 : FieldInterpretation.real.toInt? ((kp : ℝ) * 3) = some (kp * 3) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp4 : FieldInterpretation.real.toInt? ((4 : ℝ) * (kp : ℝ)) = some (4 * kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp4 : FieldInterpretation.real.toInt? ((kp : ℝ) * 4) = some (kp * 4) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0p : FieldInterpretation.real.toInt? (-(kp : ℝ)) = some (-kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -2) = some (kp + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -1) = some (kp + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 1) = some (kp + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 2) = some (kp + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -2) = some (kp + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -1) = some (kp + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 1) = some (kp + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 2) = some (kp + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -2) = some (kp + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -1) = some (kp + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 1) = some (kp + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 2) = some (kp + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -2) = some (kp + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -1) = some (kp + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 1) = some (kp + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 2) = some (kp + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.real.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.real.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.real.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.real.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbp0gt : 0 < kp := by
    have h := hcs (.gt (.var "p") (.int 0)) (by simp [rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hep] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have hbm1gt : km < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hem] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have h0 := hF.self_of_nhds
  simp [darctan, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate, Defined, eval, hem, hep, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc4 := hcs (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc4
  try simp only [hem] at hc4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc4, hem]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.real, eval, IsDifferentiable, Expr.varList, hm1, hc4, hem, hqm2, hep, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [darctan, Defined, eval, hm1, hc4, hem, hqm2, hep, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.real, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2, hem, hqm2, hep, hqp1]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [darctan, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate, Defined, eval, hm1, h2, hem, hqm2, hep, hqp1]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hem, hqm2, hep, hqp1, FieldInterpretation.toInt?_cast]
    try have hqmm30 : (km : ℝ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℝ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℝ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqpp00 : (kp : ℝ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    try have hqpp20 : (kp : ℝ) + 2 ≠ 0 := by exact_mod_cast (show kp + 2 ≠ 0 by omega)
    try have hqpp30 : (kp : ℝ) + 3 ≠ 0 := by exact_mod_cast (show kp + 3 ≠ 0 by omega)
    have hz0 : (env "a" + (env "b" * (Real.arctan (env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ kp + -1 := Or.inr (by omega)
    set P0 := (env "a" + (env "b" * (Real.arctan (env "c" + (env "d" * t))))) ^ (kp + -1) with hP0
    have hz1 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; first | assumption | (simp_all; done) | tauto
      · exact Or.inr hzz
    try rw [show (env "e" + (env "f" * t)) ^ (km + 1) = (env "e" + (env "f" * t)) ^ (km) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "e" + (env "f" * t))) (km) 1 hz1
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    set P1 := (env "e" + (env "f" * t)) ^ (km) with hP1
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       grind)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.5 #5: rewriting as another integral. -/
theorem rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.conditions
      rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.result
      rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c + d * x) ^ 2 = 0 ∨ P.powDefined (1 + (c + d * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.arctanDefined x :=
    atc.nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.arctan x) p :=
    (((hasDerivAt_fun_comp (f := fun x => x) (atc.arctan _ hbb.self_of_nhds)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.arctan (c + d * t)) p = W1 at *
  generalize I.arctan (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (c + d * t) ^ 2 = z4 at *
  field_simp

theorem rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real : rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real

/-- 5.3.5 #6: rewriting as another integral. -/
theorem rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions
      rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.result
      rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c + d * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c + d * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.arctanDefined (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (atc.nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.arctan (x⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => x⁻¹) (atc.arctan _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.arctan ((c + d * t)⁻¹)) p = W1 at *
  generalize I.arctan ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (c + d * t)⁻¹ ^ 2 = (1 + (c + d * t) ^ 2) * ((c + d * t) ^ 2)⁻¹ := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (c + d * t) ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (c + d * t) ^ 2 = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real : rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real

omit [CharZero 𝕜] in
/-- 5.3.5 #9: rewriting as another integral. -/
theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.conditions
      rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.result
      rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨-, -, hd⟩ := hcs
  have ha (x : 𝕜) : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * x) * d⁻¹ = e + f * x := by
    field_simp
    ring
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t),
      P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    Toolkit.nhds_affine hd (by simpa only [ha] using hba)
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.arctanDefined x := Toolkit.nhds_affine hd hbb
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.arctan x) p :=
    Toolkit.nhds_affine hd hbc
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  simp only [ha]
  field_simp

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.3.5 #10: rewriting as another integral. -/
theorem rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions
      rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.result
      rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c + d * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c + d * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.arctanDefined (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (atc.nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.arctan (x⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => x⁻¹) (atc.arctan _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.arctan ((c + d * t)⁻¹)) p = W1 at *
  generalize I.arctan ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (c + d * t)⁻¹ ^ 2 = (1 + (c + d * t) ^ 2) * ((c + d * t) ^ 2)⁻¹ := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (c + d * t) ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (c + d * t) ^ 2 = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real : rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real

omit [CharZero 𝕜] in
/-- 5.3.5 #9: rewriting as another integral. -/
theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.conditions
      rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.body rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.result
      rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.integrals := by
  intro env hcs t hF
  simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase, Toolkit.powerOfAPlusBTimesFunction, Toolkit.powerMOfLinearEF, Toolkit.linearExpression,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hd00 : d = 0 := by tauto
  simp only [hd00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbc := hbb.self_of_nhds
  have hbcc := hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * I.arctan c) p = W1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize I.arctan c = z1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_real : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.HoldsForAllExponents .real :=
  rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_complex : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase.HoldsForAllExponents .complex :=
  rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.5 #3: rewriting as the same integral. -/
theorem rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated.conditions
      rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated.body rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated.result
      rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated_holds_real : rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated_holds_complex : rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 5.3.5 #4: rewriting as the same integral. -/
theorem rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated.conditions
      rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated.body rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated.result
      rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated_holds_real : rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated_holds_complex : rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 5.3.5 #11: rewriting as the same integral. -/
theorem rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated.conditions
      rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated.body rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated.result
      rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated_holds_real : rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated_holds_complex : rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 5.3.5 #12: rewriting as the same integral. -/
theorem rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated.conditions
      rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated.body rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated.result
      rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated_holds_real : rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated_holds_complex : rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.x rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.conditions rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.body rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.result
      rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.integrals rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) ?_
        simp [evalWithPowers, show rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution .real :=
  rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution .complex :=
  rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.x rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.conditions rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.body rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.result
      rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.integrals rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) ?_
        simp [evalWithPowers, show rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution .real :=
  rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution .complex :=
  rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.x rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.conditions rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.body rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.result
      rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.integrals rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalWithPowers, show rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution .real :=
  rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution .complex :=
  rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.x rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.conditions rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.body rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.result
      rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.integrals rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalWithPowers, show rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution .real :=
  rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution .complex :=
  rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitution_holds_complex_integer_exponents : rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitution_holds_real_integer_exponents : rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_complex_integer_exponents : rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_real : rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_real_integer_exponents : rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitution_holds_complex_integer_exponents : rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitution_holds_real_integer_exponents : rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_complex_integer_exponents : rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_real : rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_real_integer_exponents : rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_complex_integer_exponents : rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_real : rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_real_integer_exponents : rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_complex_integer_exponents : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_complex : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_real : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_real_integer_exponents : rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule009LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real_integer_exponents
