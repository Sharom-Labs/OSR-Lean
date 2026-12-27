module

public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Toolkit.LogarithmProducts
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.Semantics
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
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

def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment (s : String) : ℂ := if s="f" ∨ s="g" ∨ s="n" ∨ s="e" ∨ s="c" ∨ s="m" ∨ s="a" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (g x)^q log(f x^m) (a + b log(c (d + e x)^n)), when g (q + 1) ≠ 0 and n ≠ 0 -/
def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "q") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1)))) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "m")) (.var "n")) (.pow (.app2 .mul (.var "g") (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))), ("I2", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "q") (.int 1))) (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0),
    .ne (.app2 .mul (.var "g") (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9304
  description := "∫ (g x)^q log(f x^m) (a + b log(c (d + e x)^n)), when g (q + 1) ≠ 0 and n ≠ 0"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:30" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#30"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment := by
    norm_num [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment "x" w) rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate rfl rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -p.1
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate] at hi
    rcases hi with rfl | rfl <;> rfl

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def Section03_03.powerLogMonomialLogLinearNondegenerateRestricted := Toolkit.ruleWithExtraConditions rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate "_constant_log_product" Toolkit.conditionsZeroLinearInLogOrConstantIntegrand

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

/-- `rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase`, stated through its shared definition. -/
def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase : CalculusRule := { Section03_03.powerLogMonomialLogLinearNondegenerateRestricted with id := "integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase" }

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.Holds .complex := by
  show Section03_03.powerLogMonomialLogLinearNondegenerateRestricted.Holds .complex
  show ReductionHolds FieldInterpretation.complex "x" Section03_03.powerLogMonomialLogLinearNondegenerateRestricted.conditions rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env gs t source
  have guard : Toolkit.AllConditionsHoldComplex env Toolkit.conditionsZeroLinearInLogOrConstantIntegrand := Toolkit.extra_conditions_hold_of_restricted_rule gs
  have old : Toolkit.AllConditionsHoldComplex env rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hq : intValue? (env "q") with _ | jq
  · have hh := source.self_of_nhds
    simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hq] at hh
  have cq := (intValue?_eq_some_iff _ _).1 hq
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hq,hm] at hh
  have cm := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hq,hm,hn] at hh
  have cn := (intValue?_eq_some_iff _ _).1 hn
  have nextq : intValue? (env "q"+1) = some (jq+1) := (intValue?_eq_some_iff _ _).2 (by rw [cq]; push_cast; ring)
  have ng := old (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simpl [Condition.Holds,Defined,eval] at ng
  have nn : jn ≠ 0 := by intro h; apply ng; rw [cn,h]; simp
  have denom (x : ℂ) (hx : Defined FieldInterpretation.complex (Function.update env "x" x) rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body) : env "d" + env "e" * x ≠ 0 := by
    intro zz
    simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hq,hm,hn,nextq,zz,zero_zpow jn nn] at hx
  have g1 := old _ (show rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions[1]! ∈ rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Condition.Holds,Defined,eval] at g1
  have g2 := old _ (show rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions[2]! ∈ rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Condition.Holds,Defined,eval] at g2
  have g3 := old _ (show rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions[3]! ∈ rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Condition.Holds,Defined,eval] at g3
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hq,hm,hn,nextq,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hq,hm,hn,nextq,assignmentWithIntegralValues,dd,g1,g2,g3] at hv ⊢
    all_goals grind
  · have cases := Toolkit.allConditionsHoldComplex_disjunctionsOfConditions_iff.mp guard
    rcases cases with hz|ho
    · have ch := Toolkit.allConditionsHoldComplex_disjunctionsOfConditions_iff.mp hz
      simp only [Toolkit.AllConditionsHoldComplex,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at ch
      simpl [Toolkit.variableExpression,Toolkit.sumExpression,Toolkit.productExpression,Toolkit.conditionVariableIsZero,Toolkit.conditionIsZero,Toolkit.conditionLogarithmFactorIsZero,Condition.Holds,Defined,eval,hq,hm,hn,nextq] at ch
      simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,hq,hm,hn,nextq,assignmentWithIntegralValues]
      rcases ch with ⟨ha,hb⟩|⟨he,h⟩
      · simp [ha,hb,hasDerivAt_const]
      · have zero : env "a"+env "b"*Complex.log (env "c"*(env "d")^jn)=0 := by
          simpa [FieldInterpretation.complex,hn] using h.2
        simp [he,zero,hasDerivAt_const]
    · have ch := Toolkit.allConditionsHoldComplex_disjunctionsOfConditions_iff.mp ho
      simp only [Toolkit.AllConditionsHoldComplex,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at ch
      simpl [Toolkit.conditionVariableIsZero,Toolkit.conditionIsZero,Condition.Holds,Defined,eval] at ch
      obtain ⟨hm0,tail⟩ : env "m"=0 ∧ (env "f"=1 ∨ env "e"=0 ∨ env "b"=0) := by tauto
      have j0 : jm=0 := by exact_mod_cast (cm.symm.trans hm0)
      have h := slopes _ (show rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals[1]! ∈ rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
      simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,hq,hm,hn,nextq,j0] at h
      have ht := source.self_of_nhds
      have baseOK : env "g"*t ≠ 0 ∨ 0 ≤ jq+1 := by simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hq,hm,hn,nextq] at ht; by_cases h : jq+1 < 0 <;> grind
      have hk : (jq:ℂ)+1 ≠ 0 := by simpa [cq] using g1.2
      simpl [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,hq,hm,hn,nextq,assignmentWithIntegralValues,hm0,j0]
      rcases tail with hf|he|hb
      · simp [hf] at h ⊢
        have J := h.const_mul (-(env "b"*env "e"*env "n"*((env "q"+1)⁻¹*(env "g")⁻¹)))
        simpa [neg_mul] using J
      · have H := Section03.hasDerivAt_const_mul_zpow_succ_div (env "g") t (Complex.log (env "f")*(env "a"+env "b"*Complex.log (env "c"*(env "d")^jn))) jq g1.1 hk baseOK
        rw [← cq] at H
        convert H using 1 <;> first | (funext w; simpl [he]; ring) | (simpl [he]; ring)
      · have H := Section03.hasDerivAt_const_mul_zpow_succ_div (env "g") t (Complex.log (env "f")*env "a") jq g1.1 hk baseOK
        rw [← cq] at H
        convert H using 1 <;> first | (funext w; simpl [hb]; ring) | (simpl [hb]; ring)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hi2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hA0 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hA1 := hc (.ne (.app2 .add (.var "q") (.int 1)) (.int 0)) (by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA1
  have hA2 := hc (.ne (.app2 .mul (.var "g") (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)) (by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, hi2] at hA2
  have hn0 : env "n" ≠ 0 := by have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q, -Real.log_eq_zero] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_m : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have eq1 : intValue? (env "q" + 1) = some (kq + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hi0 : i ≠ 0 := by intro h; apply hn0; rw [h_n, h]; simp
  have hDne : ∀ w : ℝ, 0 < env "c" * (env "d" + env "e" * w) ^ i → (env "d" + env "e" * w) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow i hi0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body →
      (kq < 0 → env "g" * w ≠ 0) ∧ 0 < env "f" * w ^ j ∧ 0 < env "c" * (env "d" + env "e" * w) ^ i := by
    intro w h
    simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hk_q, hk_m, hk_n, eq1, hm1, hi2, -Real.log_eq_zero] at h
    first | exact ⟨fun hk => mul_ne_zero (h.1.1 hk).1 (h.1.1 hk).2, h.1.2.2, h.2.2⟩ | exact ⟨fun hk => mul_ne_zero (h.1.1 hk).1 (h.1.1 hk).2, h.1.2.2, h.2.2.2⟩
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2, h3⟩ := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, hk_q, hk_m, hk_n, eq1, hm1, hi2, -Real.log_eq_zero, h2, h3, hDne w h3]
      first | done | exact fun hk => ⟨left_ne_zero_of_mul (h1 (by omega)), right_ne_zero_of_mul (h1 (by omega))⟩ | exact ⟨fun hk => ⟨left_ne_zero_of_mul (h1 (by omega)), right_ne_zero_of_mul (h1 (by omega))⟩, fun hj => by intro h0; rw [h0, zero_zpow j (by omega), mul_zero] at h2; exact lt_irrefl 0 h2⟩ | exact ⟨fun hk => ⟨left_ne_zero_of_mul (h1 (by omega)), right_ne_zero_of_mul (h1 (by omega))⟩, fun hj => by intro h0; rw [h0, zero_zpow j (by omega), mul_zero] at h2; exact lt_irrefl 0 h2⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_q, hk_m, hk_n, eq1, hm1, hi2, -Real.log_eq_zero, h2, h3, hA0, hA1, hA2]
    first | done | exact fun hk => ⟨left_ne_zero_of_mul (h1 (by omega)), right_ne_zero_of_mul (h1 (by omega))⟩ | exact ⟨fun hk => ⟨left_ne_zero_of_mul (h1 (by omega)), right_ne_zero_of_mul (h1 (by omega))⟩, fun hk => ⟨left_ne_zero_of_mul (h1 (by omega)), right_ne_zero_of_mul (h1 (by omega))⟩⟩ | exact ⟨⟨fun hk => right_ne_zero_of_mul (h1 (by omega)), fun hj => by intro h0; rw [h0, zero_zpow j (by omega), mul_zero] at h2; exact lt_irrefl 0 h2⟩, fun _ => hDne w h3⟩
  · simp only [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hG', hp1', hp2'⟩ := hBody t hF.self_of_nhds
    have hD0 := hDne t hp2'
    have hG0 : (env "g" * t) ≠ 0 ∨ 0 ≤ kq := by
      by_cases h : kq < 0
      · exact Or.inl (hG' h)
      · exact Or.inr (by omega)
    have hG1 : (env "g" * t) ≠ 0 ∨ 0 ≤ kq + 1 := by
      rcases hG0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" * t) ^ (kq + 1) * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hk_q, hk_m, hk_n, eq1, hm1, hi2, -Real.log_eq_zero]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" * t) ^ (kq + 1) * Real.log (env "f" * t ^ j) * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hk_q, hk_m, hk_n, eq1, hm1, hi2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body = (env "g" * t) ^ kq * Real.log (env "f" * t ^ j) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) := by
      simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hk_q, hk_m, hk_n, eq1, hm1, hi2, -Real.log_eq_zero]
    set W := (env "g" * (env "q" + 1))⁻¹ with hW_def
    set V := (env "q" + 1)⁻¹ with hV_def
    have hWg : (env "g" * (env "q" + 1) ^ 2)⁻¹ = W * V := by rw [hW_def, hV_def]; try casesm* _ ∧ _; field_simp
    have hU1 : env "g" * (env "q" + 1) * W = 1 := by
      rw [hW_def]; exact mul_inv_cancel₀ (by simp only [ne_eq, mul_eq_zero, not_or]; tauto)
    have hU2 : (env "q" + 1) * V = 1 := by rw [hV_def]; exact mul_inv_cancel₀ (by tauto)
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result) =
        fun w => -1 * W * (env "m" * (env "g" * w) ^ (kq + 1) * V + -1 * (env "g" * w) ^ (kq + 1) * Real.log (env "f" * w ^ j)) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w) ^ i)) +
          env "b" * env "e" * env "m" * env "n" * (W * V) * Φ "I1" w + -1 * env "b" * env "e" * env "n" * W * Φ "I2" w := by
      funext w
      rw [← hWg]
      simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_q, hk_m, hk_n, eq1, hm1, hi2, -Real.log_eq_zero, hW_def, hV_def, hi2, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hGp := HasDerivAt.comp t (hasDerivAt_zpow (kq + 1) _ hG1) ((hasDerivAt_id' t).const_mul (env "g"))
    have hL1 := Toolkit.hasDerivAt_log_monomial (env "f") t j hp1'
    have hZ := Toolkit.mul_intCast_div_self_of_monomial_pos (env "f") t j hp1'
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hL2 := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t) i hp2').comp t hDd
    have hΛ := (hL2.const_mul (env "b")).const_add (env "a")
    have hIn := ((hGp.const_mul (env "m")).mul_const V).add ((hGp.const_mul (-1)).mul hL1)
    refine ((((hIn.const_mul (-1 * W)).mul hΛ).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, Pi.add_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hG0, div_eq_mul_inv (i : ℝ)]
    have hDi : (env "d" + env "e" * t) * (env "d" + env "e" * t)⁻¹ = 1 := mul_inv_cancel₀ hD0
    generalize (env "g" * t) ^ kq = Gq
    generalize Real.log (env "f" * t ^ j) = L1
    generalize (j : ℝ) / t = Z1 at hZ ⊢
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) = Lam
    generalize (env "d" + env "e" * t)⁻¹ = Di at hDi ⊢
    generalize (env "d" + env "e" * t) = D at hDi ⊢
    clear_value W V
    simp only [h_q, h_m, h_n] at hU1 hU2 ⊢
    push_cast
    linear_combination (Gq * L1 * Lam) * hU1 + (-Gq * Lam * (j : ℝ) * W * env "g") * hU2 + (Gq * Lam * W * env "g") * hZ

end

section
open OSR OSR.Calculus

/-- integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.Holds .real := by
  show Section03_03.powerLogMonomialLogLinearNondegenerateRestricted.Holds .real
  show ReductionHolds FieldInterpretation.real "x" Section03_03.powerLogMonomialLogLinearNondegenerateRestricted.conditions Section03_03.powerLogMonomialLogLinearNondegenerateRestricted.body Section03_03.powerLogMonomialLogLinearNondegenerateRestricted.result Section03_03.powerLogMonomialLogLinearNondegenerateRestricted.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals from rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

end OSR.Rubi
