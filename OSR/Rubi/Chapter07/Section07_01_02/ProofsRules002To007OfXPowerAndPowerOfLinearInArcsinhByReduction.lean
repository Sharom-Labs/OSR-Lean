module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter07.Section07_01_02.StatedRules001To007
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolic
import OSR.Toolkit.InverseHyperbolicSine
import OSR.Toolkit.RealDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem Section07_01_02.hasDerivAt_linear_in_arsinh (a b c t : ℝ) :
    HasDerivAt (fun w : ℝ => a + b * Real.arsinh (c * w))
      (b * c * (Real.sqrt (1 + c^2 * t^2))⁻¹) t := by
  have dl : HasDerivAt (fun w : ℝ => c * w) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  refine ((((RealDerivatives.hasStrictDerivAt_arsinh _).hasDerivAt.comp t dl).const_mul b).const_add a).congr_deriv ?_
  ring_nf

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.2 (d x)^m (a+b arcsinh(c x))^n:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .gt (.int (-2)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9924
  description := "RUBI 7.1.2 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.2 (d x)^m (a+b arcsinh(c x))^n:5" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.2 (d x)^m (a+b arcsinh(c x))^n.m#5"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

set_option maxHeartbeats 800000 in
theorem rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_real_integer_exponents : rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.Holds .real := by
  apply two_integral_reduction_holds_real_of_hasDerivAt rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.body (leftSummandOrSelf (leftSummandOrSelf rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.result))
    (rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.integrals[0]!).2 (rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.integrals[1]!).2
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.result)
    (by decide) (by decide) (by decide)
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have H := hF.self_of_nhds
    ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · have H := hF.self_of_nhds
    ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g1 := hcs _ (show rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.conditions[1]! ∈ _ by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate])
  have g2 := hcs _ (show rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.conditions[2]! ∈ _ by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate])
  have g3 := hcs _ (show rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.conditions[3]! ∈ _ by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate])
  ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g1 g2 g3
  have mpos : 0 < m := by exact_mod_cast g1
  have nneg : n < -2 := by exact_mod_cast g2
  have rootPos (w : ℝ) : 0 < 1 + (env "c")^2 * w^2 := by positivity
  have root0 := (Real.sqrt_pos.2 (rootPos t)).ne'
  have rootSq := Real.sq_sqrt (rootPos t).le
  have dA := Section07_01_02.hasDerivAt_linear_in_arsinh (env "a") (env "b") (env "c") t
  have v0 : env "a" + env "b" * Real.arsinh (env "c" * t) ≠ 0 := by
    have H := hF.self_of_nhds
    ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en] at H
    have hn0 : n < 0 := by omega
    tauto
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, leftFactorOfRightSummandOrOne, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, em, en]
    tauto
  · ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, leftFactorOfRightSummandOrOne, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, em, en]
    tauto
  · filter_upwards [hF] with w hw
    ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, em, en] at hw ⊢
    have hr := (Real.sqrt_pos.2 (rootPos w)).ne'
    have hn0 : n < 0 := by omega
    have vw : env "a" + env "b" * Real.arsinh (env "c" * w) ≠ 0 := by tauto
    grind only
  · ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, FieldInterpretation.real, em, en]
    have dx := hasDerivAt_zpow m t (Or.inr mpos.le)
    have dq : HasDerivAt (fun w : ℝ => 1 + (env "c")^2 * w^2) (2 * (env "c")^2 * t) t := by
      apply ((((hasDerivAt_id t).pow 2).const_mul ((env "c")^2)).const_add 1).congr_deriv
      simp
      ring
    have ds := dq.sqrt (rootPos t).ne'
    have dv := (hasDerivAt_zpow (n + 1) _ (Or.inl v0)).comp t dA
    apply (((dx.mul ds).mul dv).mul_const _).congr_deriv
    ruleSimp [Pi.mul_apply, Function.comp_apply, Int.cast_add, Int.cast_one, add_sub_cancel_right]
    rw [real_zpow_add_one_of_neg_imp_ne_zero (x:=t) (m:=m) (by omega),
      zpow_eq_zpow_pred_mul_self (x:=t) (k:=m) (by omega),
      real_zpow_add_one_of_neg_imp_ne_zero (x:=env "a" + env "b" * Real.arsinh (env "c" * t)) (m:=n) (fun _ => v0)]
    generalize t^(m-1) = M
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t))^n = N
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) = A
    generalize Real.sqrt (1 + (env "c")^2 * t^2) = S at root0 rootSq ⊢
    field_simp [*]
    ring_nf
    simp only [rootSq]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.2 (d x)^m (a+b arcsinh(c x))^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9923
  description := "RUBI 7.1.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.2 (d x)^m (a+b arcsinh(c x))^n:2" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.2 (d x)^m (a+b arcsinh(c x))^n.m#2"

/-- integration.rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.2 (d x)^m (a+b arcsinh(c x))^n:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.var "m"))) (.app1 .cosh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1))))))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0)]
  priority := 19632
  description := "RUBI 7.1.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.2 (d x)^m (a+b arcsinh(c x))^n:6" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.2 (d x)^m (a+b arcsinh(c x))^n.m#6"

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

theorem rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction_holds_real_integer_exponents : rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n1' : intValue? (env "n" + -1 * 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n1'' : intValue? (env "n" - 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [FieldInterpretation.real] at h; exact_mod_cast h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction, Defined, eval, FieldInterpretation.real, hk_m] at h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have hm0 : 0 < km := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkm] at h; simp [FieldInterpretation.real] at h; exact_mod_cast h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n1, n1', n1'', hk_m, m1] at hw ⊢
    have hsq : 0 < 1 + env "c" ^ 2 * w ^ 2 := by positivity
    have hsq' : ¬√(1 + env "c" ^ 2 * w ^ 2) = 0 := (Real.sqrt_pos.2 hsq).ne'
    have hle : 0 ≤ 1 + env "c" ^ 2 * w ^ 2 := hsq.le
    have k1 : ¬ kn < 1 := by omega
    have k2 : ¬ km + 1 < 0 := by omega
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n1', n1'', hk_m, m1] at hw ⊢
    have hm1 : ¬ env "m" + 1 = 0 := by rw [hkm]; norm_cast; omega
    have k2 : ¬ km + 1 < 0 := by omega
    tauto
  · simp only [rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n1', n1'', hk_m, m1] at ht hΦ ⊢
    have hR : √(1 + env "c" ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hlin : HasDerivAt (fun v : ℝ => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id t).const_mul (env "c")
    have hF' := (Real.hasDerivAt_arsinh _).comp t hlin
    have hA := (hF'.const_mul (env "b")).const_add (env "a")
    have hAn := (hasDerivAt_zpow kn _ (Or.inr hn0.le)).comp t hA
    have hX := hasDerivAt_zpow (km + 1) t (Or.inr (by omega))
    have hP := (hX.mul hAn).mul_const (env "m" + 1)⁻¹
    refine HasDerivAt.congr_deriv (by
      first
        | exact hP.add ((hΦ.const_mul _).neg)
        | exact hP.add (hΦ.const_mul _)) ?_
    rw [mul_pow]
    simp only [Function.comp_def, id, one_mul, add_sub_cancel_right]
    rw [hkn]
    rw [hkm]
    have hm1 : (km : ℝ) + 1 ≠ 0 := by norm_cast; omega
    push_cast
    field_simp
    ring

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

theorem rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.conditions
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.body rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.result rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.integrals
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.substs
  intro env hc t hF
  have hmpos : 0 < env "m" := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hj : 0 < j := by rw [hm] at hmpos; exact_mod_cast hmpos
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j + 1 < 0 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hW : env "b" * env "c" ^ (j + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1))))
      (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, em1, hj1] using h
  have hb : env "b" ≠ 0 := left_ne_zero_of_mul hW
  have hcz : env "c" ≠ 0 := by
    intro h; apply hW; rw [h, zero_zpow _ (by omega), mul_zero]
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.body →
      (k < 0 → env "a" + env "b" * Real.arsinh (env "c" * w) ≠ 0) := by
    intro w h
    simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hj0] at h
    exact h
  have h0 := hD t hF.self_of_nhds
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "a" + env "b" * Real.arsinh (env "c" * t)),
      k < 0 → u ≠ 0 := by
    by_cases hk : k < 0
    · filter_upwards [eventually_ne_nhds (h0 hk)] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.substs "x" "I1" t =
      env "a" + env "b" * Real.arsinh (env "c" * t) := by
    simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.real]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simpa [Defined, eval, FieldInterpretation.real, hkn, hkm, hj0, Toolkit.intValue_real_neg_one, hb] using hu
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, em1, hj1, hW]
    · simp only [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have harg : -(env "a" * (env "b")⁻¹) +
          (env "a" + env "b" * Real.arsinh (env "c" * t)) * (env "b")⁻¹ =
          Real.arsinh (env "c" * t) := by field_simp; ring
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k * (env "c" * t) ^ j *
            Real.sqrt (1 + env "c" ^ 2 * t ^ 2))
          (env "a" + env "b" * Real.arsinh (env "c" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkn, hkm, Toolkit.intValue_real_neg_one, harg, mul_pow,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      have hA := ((Toolkit.hasDerivAt_arsinh_mul (env "c") t).const_mul (env "b")).const_add (env "a")
      have h := (hΦ'.comp t hA).const_mul (env "b" * env "c" ^ (j + 1))⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.integrals.map (·.1))
            rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.substs Φ "x" w) rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.result) =
          fun w => (env "b" * env "c" ^ (j + 1))⁻¹ *
            Φ "I1" (env "a" + env "b" * Real.arsinh (env "c" * w)) := by
        funext w
        simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, em1]
      rw [hfun]
      apply h.congr_deriv
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.body =
          t ^ j * (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k := by
        simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, eval, FieldInterpretation.real, hkn, hkm]
      rw [hEF, mul_zpow, zpow_add_one₀ hcz]
      have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have hcj : env "c" ^ j ≠ 0 := zpow_ne_zero j hcz
      generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R
      generalize env "c" ^ j = C at hcj ⊢
      field_simp

theorem rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body
    rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.result rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hW : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "n" := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hd, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hj1' : j + 1 < 0 → j < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body →
      (j < 0 → env "d" * w ≠ 0) := by
    intro w h
    simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hk0] at h
    simp only [ne_eq, mul_eq_zero, not_or]; tauto
  have hd0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hdw := hD w hw
    have hdw' : j + 1 < 0 → env "d" * w ≠ 0 := fun h => hdw (hj1' h)
    have hS : 0 < 1 + env "c" ^ 2 * w ^ 2 := by positivity
    simp only [ne_eq, mul_eq_zero, not_or] at hdw'
    simp [Defined, eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1, hS.le, hS.ne']
    tauto
  · filter_upwards [hF] with w hw
    have hdw := hD w hw
    have hdw' : j + 1 < 0 → env "d" * w ≠ 0 := fun h => hdw (hj1' h)
    simp only [ne_eq, mul_eq_zero, not_or] at hdw'
    simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, hd, hm1, hk0]
    tauto
  · simp only [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ (k - 1) *
        (Real.sqrt (1 + env "c" ^ 2 * t ^ 2))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.result) =
        fun w => (env "d" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.arsinh (env "c" * w)) ^ k * (env "d" * (env "m" + 1))⁻¹ +
          -env "b" * env "c" * env "n" * (env "d" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body =
        (env "d" * t) ^ j * (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k := by
      simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkp]
    rw [hfun, hEF]
    have hA := ((Toolkit.hasDerivAt_arsinh_mul (env "c") t).const_mul (env "b")).const_add (env "a")
    have hor : env "d" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hd0 hj)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (j + 1) _ hor).comp t ((hasDerivAt_id' t).const_mul (env "d"))
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "n" := hp.symm
    rw [hjr, hkr]
    have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R1
    generalize (env "d" * t) ^ j = P
    generalize (env "d" * t) ^ (j + 1) = P1
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.2 #3: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (op : PositiveAddOneNonzeroLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction.conditions
      rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction.result
      rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by exact op.add_one_ne _ ho1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n / (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction_holds_real : rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction.HoldsForAllExponents .real :=
  rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PositiveAddOneNonzeroLaws.real StrictOrderLaws.real

theorem rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction.HoldsForAllExponents .complex :=
  rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex PositiveAddOneNonzeroLaws.complex
    StrictOrderLaws.complex

/-- 7.1.2 #6: rewriting as another integral. -/
theorem rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.conditions
      rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.body rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.result
      rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.integrals rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hpc3, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hbb (fun x => by ring)
  have hbbr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbbn.1
  have hbbs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hpc30 := K.ne_zero _ _ hpc3
  have hbbr42 := ic.root_sq _ hbbr4.self_of_nhds
  have hbbs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4.self_of_nhds)
  have hbbs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4.self_of_nhds
  have hbi : P.powDefined (c * t) m :=
    K.defined_of_toInt?_of_ne_zero (by grind) hi1
  have hbi0 := K.ne_zero _ _ hbi
  have hmi : (∃ k : ℤ, m = k) ∨ I.lt 0 c :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base c t m hmi hbi hba.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hme1 : P.powDefined c (m + 1) := K.defined_of_eq_add_int (1) hme (by push_cast; ring)
  have hti1 : I.fn UnaryOperation.sinh (-(a * b⁻¹) + (a + b * I.fn UnaryOperation.arcsinh (c * t)) * b⁻¹) = c * t := by
    rw [show -(a * b⁻¹) + (a + b * I.fn UnaryOperation.arcsinh (c * t)) * b⁻¹ = I.fn UnaryOperation.arcsinh (c * t) by
      grind]
    exact iv.sinh_arcsinh _ hbb.self_of_nhds
  have hti2 : I.fn UnaryOperation.cosh (-(a * b⁻¹) + (a + b * I.fn UnaryOperation.arcsinh (c * t)) * b⁻¹) = I.root
    (1 + (c * t) ^ 2) 2 := by
    rw [show -(a * b⁻¹) + (a + b * I.fn UnaryOperation.arcsinh (c * t)) * b⁻¹ = I.fn UnaryOperation.arcsinh (c * t) by
      grind]
    exact (iv.cosh_arcsinh _ hbb.self_of_nhds).trans (congrArg (fun x => I.root x 2) (by ring))
  have hu1 : ∀ᶠ x in 𝓝 (a + b * I.fn UnaryOperation.arcsinh (c * t)), P.powDefined x n :=
    K.defined_nhds _ _ hbc.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (a + b * I.fn UnaryOperation.arcsinh (c * t)), I.fnDefined UnaryOperation.sinh
    (-(a * (b)⁻¹) + x * (b)⁻¹) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hu3 : ∀ᶠ x in 𝓝 (a + b * I.fn UnaryOperation.arcsinh (c * t)), P.powDefined
    (I.fn UnaryOperation.sinh (-(a * b⁻¹) + x * b⁻¹)) m :=
    (hasDerivAt_fun_comp (f := fun x => -(a * b⁻¹) + x * b⁻¹) (fc.sinh _)
      (((hasDerivAt_id' (a + b * I.fn UnaryOperation.arcsinh (c * t))).mul_const _).const_add
      _)).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (I.fn UnaryOperation.sinh (-(a * b⁻¹) + (a + b * I.fn UnaryOperation.arcsinh (c * t)) * b⁻¹)) m
      rw [hti1]
      exact hbi))
  have hu4 : ∀ᶠ x in 𝓝 (a + b * I.fn UnaryOperation.arcsinh (c * t)), I.fnDefined UnaryOperation.cosh
    (-(a * (b)⁻¹) + x * (b)⁻¹) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) h1
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + (c * t) ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).const_mul
    _).congr_deriv ?_
  simp only [hti1, hti2]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hme0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  simp only [hmp]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbbr4 hbbs4 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow c (m + 1) = W2 at *
  generalize P.pow (c * t) m = W3 at *
  generalize P.pow c m = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz3 : a + b * z2 = z3 at *
  have hbi_c : c ≠ 0 := by
    rintro rfl
    simp at hbi0
  have hbi_t : t ≠ 0 := by
    rintro rfl
    simp at hbi0
  field_simp

theorem rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_real : rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real InverseFunctionValueLaws.real
    TrigAndExpLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

theorem rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_complex : rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex TrigAndExpLaws.complex PowerAlgebraLaws.complex StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 7.1.2 #2: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions
      rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.result
      rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n / (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_real : rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_complex : rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

/-- 7.1.2 #5: splitting into two integrals. -/
theorem rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.conditions
      rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.body rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.result
      rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord2.1 _ hl1
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n * (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow t (m + (-1)) = W3 at *
  generalize P.pow t (m + 1) = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_real : rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_complex : rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_two_lt_or_lt_neg_two

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.2 #7: rewriting as the same integral. -/
theorem rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated.conditions
      rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated.body rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated.result
      rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_real : rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated.HoldsForAllExponents .real :=
  rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_complex : rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated.HoldsForAllExponents .complex :=
  rubi07_01_02Rule007XPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_complex : rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy, rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_real : rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy, rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_real_integer_exponents : rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy, rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction, rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "n")) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction_holds_real : rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction, rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "n")) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction_holds_real_integer_exponents : rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction, rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "n")) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution_holds_complex : rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0))]
    (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution, rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.complex] at h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real : rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0))]
    (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution, rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real_integer_exponents : rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0))]
    (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution, rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitution])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_02Rule006XPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_real_integer_exponents
