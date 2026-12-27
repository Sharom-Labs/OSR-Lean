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

def rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment (s : String) : ℂ := if s="b" ∨ s="f" ∨ s="e" ∨ s="n" ∨ s="c" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ x^m (a + b log(c (d + e x)^n)) (f + g log(c (d + e x)^n)), when m + 1 ≠ 0 and n ≠ 0 -/
def rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.var "a") (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "g")) (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9301
  description := "∫ x^m (a + b log(c (d + e x)^n)) (f + g log(c (d + e x)^n)), when m + 1 ≠ 0 and n ≠ 0"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:39" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#39"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment := by
    norm_num [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment "x" w) rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate rfl rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate] at hi
    subst i
    rfl

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def Section03_03.powerTwoLogLinearNondegenerateRestricted := Toolkit.ruleWithExtraConditions rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate "_constant_log_polynomial" Toolkit.conditionsConstantLogarithmOrProportionalLinears

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

/-- `rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase`, stated through its shared definition. -/
def rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase : CalculusRule := { Section03_03.powerTwoLogLinearNondegenerateRestricted with id := "integration.rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase" }

theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.Holds .complex := by
  show Section03_03.powerTwoLogLinearNondegenerateRestricted.Holds .complex
  show ReductionHolds FieldInterpretation.complex "x" Section03_03.powerTwoLogLinearNondegenerateRestricted.conditions rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env gs t source
  have guard : Toolkit.AllConditionsHoldComplex env Toolkit.conditionsConstantLogarithmOrProportionalLinears := Toolkit.extra_conditions_hold_of_restricted_rule gs
  have old : Toolkit.AllConditionsHoldComplex env rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm] at hh
  have cm := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn] at hh
  have cn := (intValue?_eq_some_iff _ _).1 hn
  have nextm : intValue? (env "m"+1) = some (jm+1) := (intValue?_eq_some_iff _ _).2 (by rw [cm]; push_cast; ring)
  have ng := old (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simpl [Condition.Holds,Defined,eval] at ng
  have nn : jn ≠ 0 := by intro h; apply ng; rw [cn,h]; simp
  have denom (x : ℂ) (hx : Defined FieldInterpretation.complex (Function.update env "x" x) rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body) : env "d" + env "e" * x ≠ 0 := by
    intro zz
    simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,nextm,zz,zero_zpow jn nn] at hx
  have g1 := old _ (show rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions[1]! ∈ rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions by simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,Condition.Holds,Defined,eval] at g1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,nextm,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,nextm,assignmentWithIntegralValues,dd,g1] at hv ⊢
    all_goals grind
  · have cases := Toolkit.allConditionsHoldComplex_disjunctionsOfConditions_iff.mp guard
    simp only [Toolkit.AllConditionsHoldComplex,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at cases
    simpl [Toolkit.conditionIsZero,Toolkit.conditionVariableIsZero,Condition.Holds,Defined,eval] at cases
    have ht := source.self_of_nhds
    have baseOK : t ≠ 0 ∨ 0 ≤ jm+1 := by simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,nextm] at ht; grind
    have hmk : (jm:ℂ)+1 ≠ 0 := by simpa [cm] using g1
    let L (w : ℂ) := Complex.log (env "c"*(env "d"+env "e"*w)^jn)
    have hp (A : ℂ) := Section03.hasDerivAt_const_mul_zpow_succ_div (1:ℂ) t A jm one_ne_zero hmk (by simpa using baseOK)
    have h := slopes _ (show rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals[0]! ∈ rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals by simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
    simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,hm,hn,nextm] at h
    simpl [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,hm,hn,nextm,assignmentWithIntegralValues]
    rcases cases with he|⟨hg,hs⟩
    · have J := hp ((env "a"+env "b"*Complex.log (env "c"*(env "d")^jn))*(env "f"+env "g"*Complex.log (env "c"*(env "d")^jn)))
      simpa [he,cm,mul_assoc] using J
    · have prod (u : ℂ) : (env "a"+env "b"*u)*(env "f"+env "g"*u) = env "a"*env "f" := by
        have bz : env "b"*env "g"=0 := mul_eq_zero.mpr hg
        linear_combination u*hs+u^2*bz
      have slope0 : HasDerivAt (Φ "I1") 0 t := by
        have bz : env "b"*env "g"=0 := mul_eq_zero.mpr hg
        simpa [hs,show 2*env "b"*env "g"=0 by rw [mul_assoc,bz,mul_zero]] using h
      have J := (hp (env "a"*env "f")).add (slope0.const_mul (-env "e"*env "n"*(env "m"+1)⁻¹))
      convert J using 1
      · funext w; simp only [one_mul,cm,Pi.add_apply]; rw [mul_assoc (_ ^ _),prod]; ring
      · simp [one_mul]; rw [mul_assoc (_ ^ _),prod]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hi2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hA0 := hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hn0 : env "n" ≠ 0 := by have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have em1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hi0 : i ≠ 0 := by intro h; apply hn0; rw [h_n, h]; simp
  have hDne : ∀ w : ℝ, 0 < env "c" * (env "d" + env "e" * w) ^ i → (env "d" + env "e" * w) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow i hi0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body →
      (k < 0 → w ≠ 0) ∧ 0 < env "c" * (env "d" + env "e" * w) ^ i := by
    intro w h
    simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, em1, hm1, hi2, -Real.log_eq_zero] at h
    first | exact ⟨h.1.1, h.1.2.2⟩ | exact ⟨h.1.1, h.2.2⟩ | tauto
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk_m, hk_n, em1, hm1, hi2, -Real.log_eq_zero, h2, hDne w h2]
    first | done | exact fun h => h1 (by omega)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, em1, hm1, hi2, -Real.log_eq_zero, h2, hA0]
    first | done | exact fun h => h1 (by omega) | exact ⟨fun h => h1 (by omega), fun _ => hDne w h2⟩
  · simp only [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hx', hpos⟩ := hBody t hF.self_of_nhds
    have hD0 := hDne t hpos
    have hx1 : t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (hx' (by omega))
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (k + 1) * (env "b" * env "f" + env "a" * env "g" + 2 * env "b" * env "g" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_n, em1, hm1, hi2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body = t ^ k * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) * (env "f" + env "g" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) := by
      simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n, em1, hm1, hi2, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result) =
        fun w => ((((w ^ (k + 1) * (env "a" + (env "b" * Real.log (env "c" * (env "d" + (env "e" * w)) ^ i)))) * (env "f" + (env "g" * Real.log (env "c" * (env "d" + (env "e" * w)) ^ i)))) * (env "m" + 1)⁻¹) + (((((-1) * env "e") * env "n") * (env "m" + 1)⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, em1, hm1, hi2, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hL := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t) i hpos).comp t hDd
    have hA := (hL.const_mul (env "b")).const_add (env "a")
    have hG := (hL.const_mul (env "g")).const_add (env "f")
    have hX := hasDerivAt_zpow (k + 1) t hx1
    refine ((((hX.mul hA).mul hG).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    generalize Real.log (env "c" * (env "d" + env "e" * t) ^ i) = L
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

/-- integration.rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.Holds .real := by
  show Section03_03.powerTwoLogLinearNondegenerateRestricted.Holds .real
  show ReductionHolds FieldInterpretation.real "x" Section03_03.powerTwoLogLinearNondegenerateRestricted.conditions Section03_03.powerTwoLogLinearNondegenerateRestricted.body Section03_03.powerTwoLogLinearNondegenerateRestricted.result Section03_03.powerTwoLogLinearNondegenerateRestricted.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals from rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

end OSR.Rubi
