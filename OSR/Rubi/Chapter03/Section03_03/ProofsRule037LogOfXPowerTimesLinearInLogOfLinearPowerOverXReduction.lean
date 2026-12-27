module

public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Toolkit.LogarithmProducts
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.Semantics
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MonomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.sampleAssignment (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="e" ∨ s="n" ∨ s="m" ∨ s="f" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ log(f x^m) (a + b log(c (d + e x)^n))/x, when 2 m ≠ 0 and n ≠ 0 -/
def rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.pow (.app2 .mul (.int 2) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .mul (.int 2) (.var "m")) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9291
  description := "∫ log(f x^m) (a + b log(c (d + e x)^n))/x, when 2 m ≠ 0 and n ≠ 0"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:29" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#29"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.sampleAssignment := by
    norm_num [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.sampleAssignment "x" w) rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate rfl rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.2 ^ 2 * p.2 * (1 / 2) + -(1 / 2 * ((p.1 + 1) * k "I1"))
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply pow_ne_zero 3 nonzero
    linear_combination eq
  · intro i hi
    simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate] at hi
    subst i
    rfl

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def Section03_03.logMonomialLogLinearOverXNondegenerateRestricted := Toolkit.ruleWithExtraConditions rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate "_zero_log_factor" Toolkit.conditionsZeroLogarithmFactorOfLinear

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

/-- `rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase`, stated through its shared definition. -/
def rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase : CalculusRule := { Section03_03.logMonomialLogLinearOverXNondegenerateRestricted with id := "integration.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase" }

theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase_holds_complex_integer_exponents : rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase.Holds .complex := by
  show Section03_03.logMonomialLogLinearOverXNondegenerateRestricted.Holds .complex
  show ReductionHolds FieldInterpretation.complex "x" Section03_03.logMonomialLogLinearOverXNondegenerateRestricted.conditions rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.body rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.result rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.integrals
  intro env gs t source
  have guard : Toolkit.AllConditionsHoldComplex env Toolkit.conditionsZeroLogarithmFactorOfLinear := Toolkit.extra_conditions_hold_of_restricted_rule gs
  have old : Toolkit.AllConditionsHoldComplex env rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm] at hh
  have cm := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn] at hh
  have cn := (intValue?_eq_some_iff _ _).1 hn
  have ng := old (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate])
  simpl [Condition.Holds,Defined,eval] at ng
  have nn : jn ≠ 0 := by intro h; apply ng; rw [cn,h]; simp
  have denom (x : ℂ) (hx : Defined FieldInterpretation.complex (Function.update env "x" x) rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.body) : env "d" + env "e" * x ≠ 0 := by
    intro zz
    simpl [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,zz,zero_zpow jn nn] at hx
  have g0 := old _ (show rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions[0]! ∈ rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions by simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate])
  simpl [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,Condition.Holds,Defined,eval] at g0
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,assignmentWithIntegralValues,dd,g0] at hv ⊢
    all_goals grind
  · have choice := Toolkit.allConditionsHoldComplex_disjunctionsOfConditions_iff.mp guard
    simp only [Toolkit.AllConditionsHoldComplex,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at choice
    simpl [Toolkit.variableExpression,Toolkit.sumExpression,Toolkit.productExpression,Toolkit.conditionVariableIsZero,Toolkit.conditionIsZero,Toolkit.conditionLogarithmFactorIsZero,Condition.Holds,Defined,eval,hm,hn] at choice
    simpl [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate,eval,FieldInterpretation.complex,hm,hn,assignmentWithIntegralValues]
    rcases choice with h | h
    · rcases h with ⟨ha,hb⟩; simp [ha,hb,hasDerivAt_const]
    · obtain ⟨he,h⟩ := h
      have zero : env "a"+env "b"*Complex.log (env "c"*(env "d")^jn)=0 := by
        simpa [FieldInterpretation.complex,hn] using h.2
      simp [he,zero,hasDerivAt_const]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate_holds_real_integer_exponents : rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.body rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.result rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hi2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hA0 := hc (.ne (.app2 .mul (.int 2) (.var "m")) (.int 0)) (by simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hn0 : env "n" ≠ 0 := by have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_m : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n

  have hi0 : i ≠ 0 := by intro h; apply hn0; rw [h_n, h]; simp
  have hj0 : j ≠ 0 := by intro h; apply hA0; rw [h_m, h]; simp
  have hDne : ∀ w : ℝ, 0 < env "c" * (env "d" + env "e" * w) ^ i → (env "d" + env "e" * w) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow i hi0, mul_zero] at h; exact lt_irrefl 0 h
  have hwne : ∀ w : ℝ, 0 < env "f" * w ^ j → w ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow j hj0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.body →
      0 < env "f" * w ^ j ∧ 0 < env "c" * (env "d" + env "e" * w) ^ i := by
    intro w h
    simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1, hi2, -Real.log_eq_zero] at h
    first | exact ⟨h.1.1.2, h.1.2.2⟩ | exact ⟨h.1.1.2, h.1.2.2.2⟩ | exact ⟨h.1.1.2, h.1.2⟩ | tauto
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1, hi2, -Real.log_eq_zero, h1, h2, hDne w h2, hwne w h1]
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hm1, hi2, -Real.log_eq_zero, h1, h2, hDne w h2, hwne w h1, hA0]
  · simp only [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hp1', hp2'⟩ := hBody t hF.self_of_nhds
    have ht0 := hwne t hp1'
    have hD0 := hDne t hp2'
    have hΦ' : HasDerivAt (Φ "I1") (Real.log (env "f" * t ^ j) ^ 2 * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_n, hm1, hi2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.body = Real.log (env "f" * t ^ j) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) * t⁻¹ := by
      simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n, hm1, hi2, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.result) =
        fun w => Real.log (env "f" * w ^ j) ^ 2 * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w) ^ i)) * (2 * env "m")⁻¹ + -1 * env "b" * env "e" * env "n" * (2 * env "m")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hm1, hi2, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hL1 := Toolkit.hasDerivAt_log_monomial (env "f") t j hp1'
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hL2 := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t) i hp2').comp t hDd
    have hΛ := (hL2.const_mul (env "b")).const_add (env "a")
    have hΛp := hΛ
    refine ((((hL1.pow 2).mul hΛp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) = Lm
    generalize Real.log (env "f" * t ^ j) = L1
    simp only [div_eq_mul_inv]
    generalize hDe : (env "d" + env "e" * t) = D at hD0 ⊢
    simp only [h_m, h_n] at *
    try casesm* _ ∧ _
    field_simp
    push_cast
    ring

end

section
open OSR OSR.Calculus

/-- integration.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase_holds_real_integer_exponents : rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerateZeroLogFactorCase.Holds .real := by
  show Section03_03.logMonomialLogLinearOverXNondegenerateRestricted.Holds .real
  show ReductionHolds FieldInterpretation.real "x" Section03_03.logMonomialLogLinearOverXNondegenerateRestricted.conditions Section03_03.logMonomialLogLinearOverXNondegenerateRestricted.body Section03_03.logMonomialLogLinearOverXNondegenerateRestricted.result Section03_03.logMonomialLogLinearOverXNondegenerateRestricted.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.conditions rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.body rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.result rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate.integrals from rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

end OSR.Rubi
