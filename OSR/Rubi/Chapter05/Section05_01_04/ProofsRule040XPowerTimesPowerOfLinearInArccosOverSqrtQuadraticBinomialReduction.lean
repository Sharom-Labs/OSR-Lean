module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules039To060OfXPowerOverSqrtQuadraticBinomialAndGeneralForms
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseSine
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi06_01_12Rule040XPowerTimesPowerOfCoshOfBinomialReductionCopyFirst : CalculusRule where
  id := "integration.release4173_6_1_12_r40"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m:40"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int (1)))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1))))) (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.pow (.var "n") (.int (2)))) (.pow (.var "p") (.int (2)))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.pow (.var "n") (.int (2)))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "n")))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))), ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "n")))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2)))))))]
  conditions := [.int (.var "m"), .int (.var "n"), .gt (.var "p") (.int (1)), .gt (.app2 .mul (.int (2)) (.var "n")) (.int (0)), .gt (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "m"))) (.app2 .mul (.int (2)) (.var "n")), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1))) (.int (0))]
  independent := ["a", "b", "m", "n", "p"]
  priority := 5951
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#40", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "e") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "n")) (.pow (.app2 .mul (.var "c") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "n") (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.var "e") (.var "m")) (.int 0)]
  priority := 12313
  description := "RUBI 5.1.4 #34"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:34" "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#34"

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

set_option maxHeartbeats 1400000 in
theorem rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_real_of_local_hasDerivAt rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body (leftSummandOrSelf (leftSummandOrSelf rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result))
    ((rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals[0]!).2) ((rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals[1]!).2)
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g1
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g4
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, em, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero'] at hw
    clear * - hw
    tauto)
  have hrad := one_sub_sq_mul_sq_pos hh
  have hsr := Real.sqrt_pos.2 hrad
  have hsr0 := hsr.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have hDom := hF.self_of_nhds
  invSimp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, em, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero'] at hDom
  repeat' casesm* _ ∧ _
  have hmpos : 1 < km := by exact_mod_cast g3
  have hnpos : 0 < kn := by exact_mod_cast g1
  have hD : 0 < (env "d"+env "e"*t^2) := by grind -ring
  have he : env "e" ≠ 0 := by assumption
  have hc : env "c" ≠ 0 := by intro h; simp [h] at g0; exact he g0
  have hfactor (v : ℝ) : env "d"+env "e"*v^2=env "d"*(1+ -((env "c")^2*v^2)) := by
    linear_combination v^2*g0
  have hd : 0 < env "d" := by
    by_contra! h
    have hnn := mul_nonpos_of_nonpos_of_nonneg h hrad.le
    rw [← hfactor t] at hnn
    exact (not_lt_of_ge hnn) hD
  have hdS := Real.sqrt_pos.2 hd
  have hdS0 := hdS.ne'
  have hdsq := Real.sq_sqrt hd.le
  have hroot (v : ℝ) : Real.sqrt (env "d"+env "e"*v^2)=Real.sqrt (env "d") * Real.sqrt (1+ -((env "c")^2*v^2)) := by
    rw [hfactor, Real.sqrt_mul hd.le]
  let k : ℝ := -(env "b"*env "f"*(kn:ℝ)) / (env "c"*(km:ℝ)) * (Real.sqrt (env "d"))⁻¹
  refine ⟨k,?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [hF] with v hv
    invSimp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, em, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero'] at hv ⊢
    repeat' casesm* _ ∧ _
    have hDv : 0 < env "d"+env "e"*v^2 := by grind -ring
    have hQv : 0 < 1+ -((env "c")^2*v^2) := by
      by_contra! h
      have hn := mul_nonpos_of_nonneg_of_nonpos hd.le h
      rw [← hfactor v] at hn
      exact (not_lt_of_ge hn) hDv
    have hsQ := (Real.sqrt_pos.2 hQv).ne'
    refine ⟨?_,?_⟩
    · (repeat' apply And.intro) <;> underGuard
    · dsimp [k]
      rw [hroot]
      field_simp [*]
  · invSimp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, em, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero']
    all_goals (repeat' apply And.intro) <;> underGuard
  · invSimp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, em, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero']
    all_goals (repeat' apply And.intro) <;> underGuard
  · invSimp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, em, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero']
    all_goals (repeat' apply And.intro) <;> underGuard
  · filter_upwards [hF] with v hv
    invSimp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, em, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero'] at hv ⊢
    repeat' casesm* _ ∧ _
    (repeat' apply And.intro) <;> underGuard
  · invSimp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, em, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', k]
    have hx1 : (env "f"*t)^(km-1) = (env "f"*t)^(km-2)*(env "f"*t) := by
      convert real_zpow_add_one_of_neg_imp_ne_zero (x:=(env "f"*t)) (m:=km-2) (by omega) using 2; omega
    rw [zpow_eq_zpow_pred_mul_self (x:=(env "f"*t)) (k:=km) (by omega), hx1, zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arccos (env "c"*t))) (k:=kn) (by omega)]
    simp only [show km + -2=km-2 by omega]
    generalize hP : (env "f"*t)^(km-2)=P
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))=V
    rw [hroot]
    generalize (Real.sqrt (env "d"))=Z at hdS0 hdsq ⊢
    generalize (Real.sqrt (1+ -((env "c")^2*t^2)))=R at hsr0 hsq ⊢
    field_simp [*]
    have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
    rw [heq]
    ring_nf
    have hP' : (env "f"*t)^(-2+km)=P := by rw [show -2+km=km-2 by omega,hP]
    invSimp [hsq, hdsq, hP']
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.4 #34: splitting into two integrals. -/
def rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions : CalculusRule := { rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate with
  id := "integration.rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:34"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .ne (.app2 .mul (.var "e") (.var "m")) (.int 0)] }

theorem rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions.conditions
      rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions.body rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions.result
      rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions, rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne_zero_of_root_ne_zero hbd.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hg1 : ¬(-(c ^ 2 * d)) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  have hg3 : ¬c ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbd.self_of_nhds hbeu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs50 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add (((((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbbr5.self_of_nhds hbbs5u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbd.self_of_nhds hbeu0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv hbe0)).const_mul _).fun_mul h1).fun_neg)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbbr5 hbbs5 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z3 at *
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
  generalize hz3 : a + b * z3 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions
      rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result
      rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate, rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions]))
    (rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_of_laws I P K ic)

theorem rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_real : rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_complex : rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real : rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_off_all_cuts : rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_complex : rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy_holds_complex : rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "m")) (.int 0))]
    (by simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy, rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.int (.var "m")) (by simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy_holds_real : rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "m")) (.int 0))]
    (by simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy, rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.int (.var "m")) (by simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy_holds_real_integer_exponents : rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "m")) (.int 0))]
    (by simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy, rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.int (.var "m")) (by simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_04Rule040XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real_integer_exponents
