module

public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Rubi.Chapter03.Section03_03.StatedRules001To013WithPowersOfLinearInLogOfLinear
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.ChainRuleSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution_holds_real_integer_exponents : rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.Holds .real := by
  apply Toolkit.substitutionHolds_of_chain_rule rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.body (rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.integrals[0]!).2 (rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.substs[0]!).2 (Toolkit.leftFactorOrSelf rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions[0]! ∈ rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions by simp [rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution])
  have g1 := guards _ (show rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions[1]! ∈ rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions by simp [rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution])
  normalise [rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution,Toolkit.leftFactorOrSelf,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0 g1 source ⊢
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let g := env "g"
  let u := f+g*t
  have pos : 0<c*(d+e*t) := source.1.self_of_nhds
  have nz : u≠0 := source.2.self_of_nhds
  have hn : g≠0 := by
    intro hz
    change env "g"=0 at hz
    have zc : env "c" = 0 := by
      apply (mul_eq_zero.mp (show env "c"*(env "e"*env "f"+ -(env "d"*env "g"))=0 by linarith [g1])).resolve_right g0
    simp [c,zc] at pos
  have idLog : 1 + c*e*u*g⁻¹ = c*(d+e*t) := by
    dsimp only [u,c,d,e,f,g] at *
    field_simp [hn]
    linear_combination g1
  have nearPos := Toolkit.eventually_pos_of_continuousAt (f:=fun y => 1+c*e*y*g⁻¹) (t:=u) (by fun_prop) (idLog ▸ pos)
  have nearNz := continuousAt_id.eventually_ne nz
  refine ⟨hn,⟨⟨hn,nearPos⟩,nearNz⟩,g,?_,?_⟩
  · simpa using (hasDerivAt_id t).const_mul g
  · change (env "a"+env "b"*Real.log (c*(d+e*t)))*u⁻¹ =
      g⁻¹*((env "a"+env "b"*Real.log (1+c*e*u*g⁻¹))*u⁻¹)*g
    rw [idLog]
    field_simp

theorem rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution_holds_complex_integer_exponents : rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.Holds .complex := by
  apply Toolkit.substitutionHolds_of_chain_rule rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.body (rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.integrals[0]!).2 (rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.substs[0]!).2 (Toolkit.leftFactorOrSelf rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions[0]! ∈ rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions by simp [rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution])
  have g1 := guards _ (show rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions[1]! ∈ rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions by simp [rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution])
  normalise [rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution,Toolkit.leftFactorOrSelf,Condition.Holds,Defined,eval,FieldInterpretation.complex] at g0 g1 source ⊢
  let c : ℂ := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let g := env "g"
  let u := f+g*t
  have pos : c*(d+e*t) ≠ 0 := mul_ne_zero source.1.1 source.1.2.self_of_nhds
  have nz : u≠0 := source.2.self_of_nhds
  have hn : g≠0 := by
    intro hz
    change env "g"=0 at hz
    have zc : env "c" = 0 := by
      apply (mul_eq_zero.mp (show env "c"*(env "e"*env "f"+ -(env "d"*env "g"))=0 by linear_combination g1 - hz)).resolve_right g0
    simp [c,zc] at pos
  have idLog : 1 + c*e*u*g⁻¹ = c*(d+e*t) := by
    dsimp only [u,c,d,e,f,g] at *
    field_simp [hn]
    linear_combination g1
  have nearPos := (show ContinuousAt (fun y : ℂ => 1+c*e*y*g⁻¹) u by fun_prop).eventually_ne (idLog ▸ pos)
  have nearNz := continuousAt_id.eventually_ne nz
  refine ⟨hn,⟨⟨hn,nearPos⟩,nearNz⟩,g,?_,?_⟩
  · simpa using (hasDerivAt_id t).const_mul g
  ·
    change (env "a"+env "b"*Complex.log (c*(d+e*t)))*u⁻¹ =
      g⁻¹*((env "a"+env "b"*Complex.log (1+c*e*u*g⁻¹))*u⁻¹)*g
    rw [idLog]
    field_simp

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment (s : String) : ℂ := if s="f" then 2 else if s="a" ∨ s="b" ∨ s="c" ∨ s="e" ∨ s="g" ∨ s="n" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (f + g x)^q (a + b log(c (d + e x)^n)), when g (q + 1) ≠ 0 and n ≠ 0 -/
def rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0), .ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9151
  description := "∫ (f + g x)^q (a + b log(c (d + e x)^n)), when g (q + 1) ≠ 0 and n ≠ 0"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:7" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#7"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment := by
    norm_num [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment "x" w) rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate rfl rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := (2 + p.1) * (1 + p.2) + -((p.1 + 1) * k "I1")
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate] at hi
    subst i
    rfl

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_add_one _root_.OSR.Toolkit.intValue_complex_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

def Section03_03.conditionBOrEIsZero : Condition := .or (.eq (.var "b") (.int 0)) (.eq (.var "e") (.int 0))

def rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase : CalculusRule := { rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate with
  id := rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.id ++ "ConstantLogCase"
  conditions := rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions ++ [Section03_03.conditionBOrEIsZero] }

theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.conditions rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env guards t source
  have hc (g : Condition) (hg : g ∈ rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions) := guards g (List.mem_append_left _ hg)
  have extra := guards Section03_03.conditionBOrEIsZero (by simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase])
  simp [Section03_03.conditionBOrEIsZero,Condition.Holds,Defined,eval,FieldInterpretation.complex] at extra
  change ∀ᶠ z in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" z) rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body at source
  have hF := source

  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.var "q") (.int (-1))) (by normalise [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN0
  have hN1 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int 0)) (by normalise [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN1
  have hN2 := hc (.ne (.var "n") (.int 0)) (by normalise [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN2
  rcases hk_q : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_q] at h
  have h_q : env "q" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_q, hk_n] at h
  have h_n : env "n" = (i : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "q" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hi0 : i ≠ 0 := by intro h; apply hN2; rw [h_n, h]; simp
  have hBne : ∀ w, env "c" * (env "d" + env "e" * w) ^ i ≠ 0 → (env "d" + env "e" * w) ≠ 0 := by
    intro w h h0
    rw [h0, zero_zpow i hi0, mul_zero] at h
    exact h rfl
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body →
      (k < 0 → ¬(env "f" + env "g" * w) = 0) ∧ env "c" * (env "d" + env "e" * w) ^ i ≠ 0 := by
    intro w h
    normalise [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hk_q, hk_n] at h
    exact ⟨h.1, mul_ne_zero h.2.2.1 h.2.2.2⟩
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hD w hw
    normalise [Defined, eval, FieldInterpretation.complex, hk_q, e1, hm1]
    exact ⟨fun h => h1 (by omega), hBne w h2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hD w hw
    normalise [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithIntegralValues, hk_n, e1, hm1, hN1]
    exact ⟨fun h => h1 (by omega), fun _ => hBne w h2', (mul_ne_zero_iff.mp h2')⟩
  · simp only [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hF0, hpos⟩ := hD t hF.self_of_nhds
    have hFk : (env "f" + env "g" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hF0 h)
      · exact Or.inr (by omega)
    have hK : (k:ℂ)+1≠0 := by simpa [h_q] using hN1.2
    rcases extra with hb | he
    · have hp := Section03.hasDerivAt_linear_power_primitive (env "f") (env "g") (env "a") t k hFk hN1.1 hK
      simpa [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,assignmentWithIntegralValues,e1,hk_q,hk_n,hm1,hb,h_q] using hp
    · have hp := Section03.hasDerivAt_linear_power_primitive (env "f") (env "g") (env "a"+env "b"*Complex.log (env "c"*(env "d")^i)) t k hFk hN1.1 hK
      simpa [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,assignmentWithIntegralValues,e1,hk_q,hk_n,hm1,he,h_q] using hp

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.var "q") (.int (-1))) (by simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN0
  have hN1 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN1
  have hN2 := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN2
  rcases hk_q : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q] at h
  have h_q : env "q" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q, hk_n] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "q" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hi0 : i ≠ 0 := by intro h; apply hN2; rw [h_n, h]; simp
  have hBne : ∀ w, 0 < env "c" * (env "d" + env "e" * w) ^ i → (env "d" + env "e" * w) ≠ 0 := by
    intro w h h0
    rw [h0, zero_zpow i hi0, mul_zero] at h
    exact lt_irrefl 0 h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body →
      (k < 0 → ¬(env "f" + env "g" * w) = 0) ∧ 0 < env "c" * (env "d" + env "e" * w) ^ i := by
    intro w h
    simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hk_q, hk_n] at h
    first | exact ⟨h.1, h.2.2⟩ | exact ⟨h.1, h.2⟩ | tauto
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hk_q, e1, hm1]
    exact ⟨fun h => h1 (by omega), hBne w h2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hD w hw
    simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_n, e1, hm1, hN1]
    exact ⟨fun h => h1 (by omega), fun _ => hBne w h2', h2'⟩
  · simp only [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hF0, hpos⟩ := hD t hF.self_of_nhds
    have hD0 := hBne t hpos
    have hFk : (env "f" + env "g" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hF0 h)
      · exact Or.inr (by omega)
    have hFk1 : (env "f" + env "g" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hFk with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result) =
        fun w => (env "f" + env "g" * w) ^ (k + 1) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w) ^ i)) * (env "g" * (env "q" + 1))⁻¹ +
          -1 * env "b" * env "e" * env "n" * (env "g" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_n, e1, hm1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hFd : HasDerivAt (fun w => (env "f" + env "g" * w)) (env "g") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hFp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hFk1) hFd
    have hL := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t) i hpos).comp t hDd
    have hΛ := (hL.const_mul (env "b")).const_add (env "a")
    refine (((hFp.mul hΛ).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hk_q, hk_n, e1, hm1]
    rw [Toolkit.real_zpow_succ_of _ _ hFk]
    simp only [h_q, h_n] at *
    try casesm* _ ∧ _
    first | (field_simp; ring)

end

section
open OSR OSR.Calculus

/-- integration.rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.conditions rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.body rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.result rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals from rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

end OSR.Rubi
