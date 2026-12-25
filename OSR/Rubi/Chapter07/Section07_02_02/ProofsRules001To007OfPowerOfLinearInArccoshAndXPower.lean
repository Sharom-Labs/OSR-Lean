module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter07.Section07_02_02.StatedRules001To007
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.ComplexArccosh
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolic
import OSR.Toolkit.InverseHyperbolicCosine
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .gt (.int (-2)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 11962
  description := "RUBI 7.2.2 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n:5" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n.m#5"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

set_option maxHeartbeats 800000 in
theorem rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real_integer_exponents : rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.Holds .real := by
  apply two_integral_reduction_holds_real_of_hasDerivAt rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.body (leftSummandOrSelf (leftSummandOrSelf rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.result))
    (rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.integrals[0]!).2 (rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.integrals[1]!).2
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.result)
    (by decide) (by decide) (by decide)
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _|m
  · have H := hF.self_of_nhds
    ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at H
  rcases hn : intValue? (env "n") with _|n
  · have H := hF.self_of_nhds
    ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g1 := hcs _ (show rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.conditions[1]! ∈ _ by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate])
  have g2 := hcs _ (show rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.conditions[2]! ∈ _ by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate])
  have g3 := hcs _ (show rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.conditions[3]! ∈ _ by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate])
  ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g1 g2 g3
  have mpos : 0 < m := by exact_mod_cast g1
  have nneg : n < -2 := by exact_mod_cast g2
  have ct := Toolkit.one_lt_mul_of_eventually_one_le (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en] at hw
    tauto)
  have nearCT : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (lt_mem_nhds ct)
  have ppos : 0 < 1+env "c"*t := by linarith
  have npos : 0 < -1+env "c"*t := by linarith
  have p0 := (Real.sqrt_pos.2 ppos).ne'
  have n0 := (Real.sqrt_pos.2 npos).ne'
  have psq := Real.sq_sqrt ppos.le
  have nsq := Real.sq_sqrt npos.le
  have dA := hasDerivAt_const_add_mul_arcosh (a:=env "a") (b:=env "b") ct
  have v0 : env "a"+env "b"*Real.arcosh (env "c"*t) ≠ 0 := by
    have hh := hF.self_of_nhds
    ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en] at hh
    have z : n<0 := by omega
    tauto
  repeat' casesm* _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, leftFactorOfRightSummandOrOne, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, em, en]
    tauto
  · ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, leftFactorOfRightSummandOrOne, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, em, en]
    tauto
  · filter_upwards [hF,nearCT] with w hw hct
    ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, em, en] at hw ⊢
    have hp : 0 < 1+env "c"*w := by linarith only [hct]
    have hn' : 0 < -1+env "c"*w := by linarith only [hct]
    have hpr := (Real.sqrt_pos.2 hp).ne'
    have hnr := (Real.sqrt_pos.2 hn').ne'
    have nz : n<0 := by omega
    have vw : env "a"+env "b"*Real.arcosh (env "c"*w) ≠ 0 := by tauto
    grind only
  · ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, FieldInterpretation.real, em, en]
    have dx := (hasDerivAt_zpow m t (Or.inr mpos.le))
    have dl := (hasDerivAt_id' t).const_mul (env "c")
    have dp := (dl.const_add 1).sqrt ppos.ne'
    have dn := (dl.const_add (-1)).sqrt npos.ne'
    have dv := (hasDerivAt_zpow (n+1) _ (Or.inl v0)).comp t dA
    apply ((((dx.mul dp).mul dn).mul dv).mul_const _).congr_deriv
    ruleSimp [Pi.mul_apply, Function.comp_apply, Int.cast_add, Int.cast_one, add_sub_cancel_right]
    rw [real_zpow_add_one_of_neg_imp_ne_zero (x:=t) (m:=m) (by omega),
      zpow_eq_zpow_pred_mul_self (x:=t) (k:=m) (by omega),
      real_zpow_add_one_of_neg_imp_ne_zero (x:=env "a"+env "b"*Real.arcosh (env "c"*t)) (m:=n) (fun _ => v0)]
    generalize t^(m-1)=M
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))^n=N
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))=A
    generalize Real.sqrt (1+env "c"*t)=P at p0 psq ⊢
    generalize Real.sqrt (-1+env "c"*t)=Q at n0 nsq ⊢
    field_simp [*]
    ring_nf
    simp only [psq,nsq]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .tanh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1))))))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 19385
  description := "RUBI 7.2.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n:1" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n.m#1"

/-- integration.rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 11954
  description := "RUBI 7.2.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n:2" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n.m#2"

/-- integration.rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app1 .cosh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.var "m"))) (.app1 .sinh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1))))))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0)]
  priority := 19320
  description := "RUBI 7.2.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n:6" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n.m#6"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction_holds_real_integer_exponents : rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.body rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.result rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n1' : intValue? (env "n" + -1 * 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n1'' : intValue? (env "n" - 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [FieldInterpretation.real] at h; exact_mod_cast h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, Defined, eval, FieldInterpretation.real, hk_m] at h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have hm0 : 0 < km := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkm] at h; simp [FieldInterpretation.real] at h; exact_mod_cast h
  have hpt : ∀ z, Defined FieldInterpretation.real (Function.update env "x" z) rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.body → 1 ≤ env "c" * z := by
    intro z hz; simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, Defined, eval, FieldInterpretation.real, hk_n, hk_m, m1] at hz; tauto
  have hstr : ∀ᶠ w in 𝓝 t, 1 < env "c" * w :=
    hF.eventually_nhds.mono fun w hw => Toolkit.one_lt_mul_of_eventually_one_le (hw.mono fun z hz => hpt z hz)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF, hstr] with w hw hs
    simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n1, n1', n1'', hk_m, m1] at hw ⊢
    have hq1 : ¬√(1 + env "c" * w) = 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hq2 : ¬√(-1 + env "c" * w) = 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hle : 0 ≤ 1 + env "c" * w := by linarith
    have hle' : 1 ≤ env "c" * w := hs.le
    have k1 : ¬ kn < 1 := by omega
    have k2 : ¬ km + 1 < 0 := by omega
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n1', n1'', hk_m, m1] at hw ⊢
    have hm1 : ¬ env "m" + 1 = 0 := by rw [hkm]; norm_cast; omega
    have k2 : ¬ km + 1 < 0 := by omega
    tauto
  · simp only [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n1', n1'', hk_m, m1] at ht hΦ ⊢
    have hs0 := hstr.self_of_nhds
    have hR1 : √(1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hR2 : √(-1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hlin : HasDerivAt (fun v : ℝ => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id t).const_mul (env "c")
    have hF' := (Real.hasDerivAt_arcosh (Set.mem_Ioi.2 hs0)).comp t hlin
    have hA := (hF'.const_mul (env "b")).const_add (env "a")
    have hAn := (hasDerivAt_zpow kn _ (Or.inr hn0.le)).comp t hA
    have hX := hasDerivAt_zpow (km + 1) t (Or.inr (by omega))
    have hP := (hX.mul hAn).mul_const (env "m" + 1)⁻¹
    refine HasDerivAt.congr_deriv (by
      first
        | exact hP.add ((hΦ.const_mul _).neg)
        | exact hP.add (hΦ.const_mul _)) ?_
    rw [show (env "c" * t) ^ 2 - 1 = (-1 + env "c" * t) * (1 + env "c" * t) by ring, Real.sqrt_mul (by linarith)]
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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real_integer_exponents : rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.conditions rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.body
    rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.result rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.integrals
  intro env hc t hF
  have hW : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "n" := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hd, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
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
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.body →
      (j < 0 → env "d" * w ≠ 0) ∧ 1 ≤ env "c" * w := by
    intro w h
    simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hk0] at h
    refine ⟨?_, ?_⟩
    · simp only [ne_eq, mul_eq_zero, not_or]; tauto
    · tauto
  have hd0 := (hD t hF.self_of_nhds).1
  have hct := Toolkit.one_lt_mul_of_eventually_one_le (hF.mono fun w hw => (hD w hw).2)
  have hnear1 : ∀ᶠ w in 𝓝 t, 1 < env "c" * w :=
    ((continuous_const.mul continuous_id).continuousAt (x := t)).eventually (Ioi_mem_nhds hct)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF, hnear1] with w hw hw1
    have hdw := (hD w hw).1
    have hdw' : j + 1 < 0 → env "d" * w ≠ 0 := fun h => hdw (hj1' h)
    have hS1 : 0 < 1 + env "c" * w := by linarith
    have hS2 : 0 < -1 + env "c" * w := by linarith
    simp only [ne_eq, mul_eq_zero, not_or] at hdw'
    simp [Defined, eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1, hS1.le, hS2.le, hS1.ne',
      hS2.ne', hw1.le]
    tauto
  · filter_upwards [hF] with w hw
    have hdw := (hD w hw).1
    have hdw' : j + 1 < 0 → env "d" * w ≠ 0 := fun h => hdw (hj1' h)
    simp only [ne_eq, mul_eq_zero, not_or] at hdw'
    simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, hd, hm1, hk0,
      (hD w hw).2]
    tauto
  · simp only [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ (k - 1) *
        (Real.sqrt (1 + env "c" * t) * Real.sqrt (-1 + env "c" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.result) =
        fun w => (env "d" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.arcosh (env "c" * w)) ^ k * (env "d" * (env "m" + 1))⁻¹ +
          -env "b" * env "c" * env "n" * (env "d" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.body =
        (env "d" * t) ^ j * (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k := by
      simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkp]
    rw [hfun, hEF]
    have hA := ((Toolkit.hasDerivAt_arcosh_const_mul hct).const_mul (env "b")).const_add (env "a")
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
    have hS1 : Real.sqrt (1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hS2 : Real.sqrt (-1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    generalize (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k = R1
    generalize (env "d" * t) ^ j = P
    generalize (env "d" * t) ^ (j + 1) = P1
    field_simp
    ring

theorem rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.conditions
    rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.body rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.result rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.integrals
    rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.substs
  intro env hc t hF
  have hmpos : 0 < env "m" := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hj : 0 < j := by rw [hm] at hmpos; exact_mod_cast hmpos
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j + 1 < 0 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hW : env "b" * env "c" ^ (j + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1))))
      (.int 0)) (by simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, em1, hj1] using h
  have hb : env "b" ≠ 0 := left_ne_zero_of_mul hW
  have hcz : env "c" ≠ 0 := by
    intro h; apply hW; rw [h, zero_zpow _ (by omega), mul_zero]
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.body →
      (k < 0 → env "a" + env "b" * Real.arcosh (env "c" * w) ≠ 0) ∧ 1 ≤ env "c" * w := by
    intro w h
    simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hj0] at h
    tauto
  have h0 := (hD t hF.self_of_nhds).1
  have hct := Toolkit.one_lt_mul_of_eventually_one_le (hF.mono fun w hw => (hD w hw).2)
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "a" + env "b" * Real.arcosh (env "c" * t)),
      k < 0 → u ≠ 0 := by
    by_cases hk : k < 0
    · filter_upwards [eventually_ne_nhds (h0 hk)] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.substs "x" "I1" t =
      env "a" + env "b" * Real.arcosh (env "c" * t) := by
    simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.real, (hD w hw).2]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simpa [Defined, eval, FieldInterpretation.real, hkn, hkm, hj0, Toolkit.intValue_real_neg_one, hb] using hu
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, em1, hj1, hW]
    · simp only [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have harg : -(env "a" * (env "b")⁻¹) +
          (env "a" + env "b" * Real.arcosh (env "c" * t)) * (env "b")⁻¹ =
          Real.arcosh (env "c" * t) := by field_simp; ring
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k *
            Real.cosh (Real.arcosh (env "c" * t)) ^ j * Real.sinh (Real.arcosh (env "c" * t)))
          (env "a" + env "b" * Real.arcosh (env "c" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkn, hkm, Toolkit.intValue_real_neg_one, harg,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      have hA := ((Toolkit.hasDerivAt_arcosh_const_mul hct).const_mul (env "b")).const_add (env "a")
      have h := (hΦ'.comp t hA).const_mul (env "b" * env "c" ^ (j + 1))⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.integrals.map (·.1))
            rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.substs Φ "x" w) rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.result) =
          fun w => (env "b" * env "c" ^ (j + 1))⁻¹ *
            Φ "I1" (env "a" + env "b" * Real.arcosh (env "c" * w)) := by
        funext w
        simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, em1]
      rw [hfun]
      apply h.congr_deriv
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.body =
          t ^ j * (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k := by
        simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, eval, FieldInterpretation.real, hkn, hkm]
      rw [hEF, Real.cosh_arcosh hct.le, Real.sinh_arcosh hct.le,
        show (env "c" * t) ^ 2 - 1 = (1 + env "c" * t) * (-1 + env "c" * t) by ring,
        Real.sqrt_mul (by linarith), mul_zpow, zpow_add_one₀ hcz]
      have n1 : Real.sqrt (1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have n2 : Real.sqrt (-1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have hcj : env "c" ^ j ≠ 0 := zpow_ne_zero j hcz
      generalize (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k = R
      generalize env "c" ^ j = C at hcj ⊢
      field_simp

theorem rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.conditions
    rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.body rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.result rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.integrals
    rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.substs
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "n" := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.body →
      (k < 0 → env "a" + env "b" * Real.arcosh (env "c" * w) ≠ 0) ∧ 1 ≤ env "c" * w ∧
        w ≠ 0 := by
    intro w h
    simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one] at h
    tauto
  have h0 := (hD t hF.self_of_nhds).1
  have hct := Toolkit.one_lt_mul_of_eventually_one_le (hF.mono fun w hw => (hD w hw).2.1)
  have ht0 := (hD t hF.self_of_nhds).2.2
  have hcz : env "c" ≠ 0 := by
    intro h; rw [h, zero_mul] at hct; linarith
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "a" + env "b" * Real.arcosh (env "c" * t)),
      k < 0 → u ≠ 0 := by
    by_cases hk : k < 0
    · filter_upwards [eventually_ne_nhds (h0 hk)] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.substs "x" "I1" t =
      env "a" + env "b" * Real.arcosh (env "c" * t) := by
    simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.real, (hD w hw).2.1]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simpa [Defined, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, hb] using hu
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hb]
    · simp only [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have harg : -(env "a" * (env "b")⁻¹) +
          (env "a" + env "b" * Real.arcosh (env "c" * t)) * (env "b")⁻¹ =
          Real.arcosh (env "c" * t) := by field_simp; ring
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k *
            Real.tanh (Real.arcosh (env "c" * t)))
          (env "a" + env "b" * Real.arcosh (env "c" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, harg,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      have hA := ((Toolkit.hasDerivAt_arcosh_const_mul hct).const_mul (env "b")).const_add (env "a")
      have h := (hΦ'.comp t hA).const_mul (env "b")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.integrals.map (·.1))
            rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.substs Φ "x" w) rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.result) =
          fun w => (env "b")⁻¹ *
            Φ "I1" (env "a" + env "b" * Real.arcosh (env "c" * w)) := by
        funext w
        simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.body =
          (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k * t⁻¹ := by
        simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one]
      rw [hEF, Real.tanh_arcosh hct.le,
        show (env "c" * t) ^ 2 - 1 = (1 + env "c" * t) * (-1 + env "c" * t) by ring,
        Real.sqrt_mul (by linarith)]
      have n1 : Real.sqrt (1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have n2 : Real.sqrt (-1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.2 #3: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (op : PositiveAddOneNonzeroLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.conditions
      rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.body rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.result
      rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbbn := chc.eventually_sqrt_factors_defined_ne_zero ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by exact op.add_one_ne _ ho1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3, hbbr5, hbbs5] with x hba hbb hbc hbbr3 hbbs3 hbbr5
      hbbs5
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n / (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction_holds_real : rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .real :=
  rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real PositiveAddOneNonzeroLaws.real
    StrictOrderLaws.real

theorem rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction_holds_complex : rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .complex :=
  rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex PositiveAddOneNonzeroLaws.complex StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 7.2.2 #2: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.conditions
      rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.body rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.result
      rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := chc.eventually_sqrt_factors_defined_ne_zero ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3, hbbr5, hbbs5] with x hba hbb hbc hbbr3 hbbs3 hbbr5
      hbbs5
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n / (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real : rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.HoldsForAllExponents .real :=
  rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real
    StrictOrderLaws.real

theorem rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_complex : rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex StrictOrderLaws.complex

/-- 7.2.2 #6: rewriting as another integral. -/
theorem rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (cv : ArccoshValueLaws I) (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
      (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.conditions
      rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.body rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.result
      rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.integrals rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hpc3, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := chc.eventually_sqrt_factors_defined_ne_zero ic hbb
  have hbbr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hpc30 := K.ne_zero _ _ hpc3
  have hbbr42 := ic.root_sq _ hbbr4.self_of_nhds
  have hbbs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4.self_of_nhds)
  have hbbs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4.self_of_nhds
  have hbbr62 := ic.root_sq _ hbbr6.self_of_nhds
  have hbbs6u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr6.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs6.self_of_nhds)
  have hbbs60 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs6.self_of_nhds
  have hbi : P.powDefined (c * t) m :=
    K.defined_of_toInt?_of_ne_zero (by grind) hi1
  have hbi0 := K.ne_zero _ _ hbi
  have hmi : (∃ k : ℤ, m = k) ∨ I.lt 0 c :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base c t m hmi hbi hba.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hme1 : P.powDefined c (m + 1) := K.defined_of_eq_add_int (1) hme (by push_cast; ring)
  have hti1 : I.fn UnaryOperation.cosh (-(a * b⁻¹) + (a + b * I.fn UnaryOperation.arccosh (c * t)) * b⁻¹) = c * t := by
    rw [show -(a * b⁻¹) + (a + b * I.fn UnaryOperation.arccosh (c * t)) * b⁻¹ = I.fn UnaryOperation.arccosh (c * t) by
      grind]
    exact cv.cosh_arccosh _ hbb.self_of_nhds
  have hti2 : I.fn UnaryOperation.sinh (-(a * b⁻¹) + (a + b * I.fn UnaryOperation.arccosh (c * t)) * b⁻¹) = I.root
    (-1 + c * t) 2 * I.root (1 + c * t) 2 := by
    rw [show -(a * b⁻¹) + (a + b * I.fn UnaryOperation.arccosh (c * t)) * b⁻¹ = I.fn UnaryOperation.arccosh (c * t) by
      grind]
    exact cv.sinh_arccosh _ hbb.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (a + b * I.fn UnaryOperation.arccosh (c * t)), P.powDefined x n :=
    K.defined_nhds _ _ hbc.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (a + b * I.fn UnaryOperation.arccosh (c * t)), I.fnDefined UnaryOperation.cosh
    (-(a * (b)⁻¹) + x * (b)⁻¹) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hu3 : ∀ᶠ x in 𝓝 (a + b * I.fn UnaryOperation.arccosh (c * t)), P.powDefined
    (I.fn UnaryOperation.cosh (-(a * b⁻¹) + x * b⁻¹)) m :=
    (hasDerivAt_fun_comp (f := fun x => -(a * b⁻¹) + x * b⁻¹) (fc.cosh _)
      (((hasDerivAt_id' (a + b * I.fn UnaryOperation.arccosh (c * t))).mul_const _).const_add
      _)).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (I.fn UnaryOperation.cosh (-(a * b⁻¹) + (a + b * I.fn UnaryOperation.arccosh (c * t)) * b⁻¹)) m
      rw [hti1]
      exact hbi))
  have hu4 : ∀ᶠ x in 𝓝 (a + b * I.fn UnaryOperation.arccosh (c * t)), I.fnDefined UnaryOperation.sinh
    (-(a * (b)⁻¹) + x * (b)⁻¹) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) h1
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs4u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).const_mul _).congr_deriv ?_
  simp only [hti1, hti2]
  have hp1 : P.pow c (m + 1) = P.pow c m * c ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hme0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  simp only [hmp]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbbr4 hbbs4 hbbr6 hbbs6 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W1 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow c (m + 1) = W2 at *
  generalize P.pow (c * t) m = W3 at *
  generalize P.pow c m = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz3 : a + b * z1 = z3 at *
  have hbi_c : c ≠ 0 := by
    rintro rfl
    simp at hbi0
  have hbi_t : t ≠ 0 := by
    rintro rfl
    simp at hbi0
  field_simp

theorem rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate_holds_real : rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real
    ArccoshValueLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

theorem rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate_holds_complex : rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex ArccoshValueLaws.complex TrigAndExpLaws.complex PowerAlgebraLaws.complex StrictOrderLaws.complex

/-- 7.2.2 #5: splitting into two integrals. -/
theorem rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.conditions
      rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.body rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.result
      rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord2.1 _ hl1
  have hbbn := chc.eventually_sqrt_factors_defined_ne_zero ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3, hbbr5, hbbs5] with x hba hbb hbc hbbr3 hbbs3 hbbr5
      hbbs5
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => 1 + c * v) (ic.root _ hbbr5.self_of_nhds hbbs5u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => -1 + c * v) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n * (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow t (m + (-1)) = W3 at *
  generalize P.pow t (m + 1) = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real : rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.HoldsForAllExponents .real :=
  rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.2 #7: rewriting as the same integral. -/
theorem rubi07_02_02Rule007XPowerTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_02Rule007XPowerTimesPowerOfLinearInArccoshUnevaluated.conditions
      rubi07_02_02Rule007XPowerTimesPowerOfLinearInArccoshUnevaluated.body rubi07_02_02Rule007XPowerTimesPowerOfLinearInArccoshUnevaluated.result
      rubi07_02_02Rule007XPowerTimesPowerOfLinearInArccoshUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_02_02Rule007XPowerTimesPowerOfLinearInArccoshUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_02_02Rule007XPowerTimesPowerOfLinearInArccoshUnevaluated_holds_real : rubi07_02_02Rule007XPowerTimesPowerOfLinearInArccoshUnevaluated.HoldsForAllExponents .real :=
  rubi07_02_02Rule007XPowerTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_02_02Rule007XPowerTimesPowerOfLinearInArccoshUnevaluated_holds_complex : rubi07_02_02Rule007XPowerTimesPowerOfLinearInArccoshUnevaluated.HoldsForAllExponents .complex :=
  rubi07_02_02Rule007XPowerTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReduction_holds_real : rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReduction, rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReduction_holds_real_integer_exponents : rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReduction, rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_02Rule002XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction_holds_real : rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction, rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "n")) (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction_holds_real_integer_exponents : rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction, rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "n")) (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution_holds_real : rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0))]
    (by simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution, rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution])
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
    rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution_holds_real_integer_exponents : rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0))]
    (by simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution, rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitution])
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
    rubi07_02_02Rule006XPowerTimesPowerOfLinearInArccoshSubstitutionNondegenerate_holds_real_integer_exponents
