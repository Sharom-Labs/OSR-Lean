module

public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules001To025
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.sampleAssignment (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="e" ∨ s="g" ∨ s="n" ∨ s="B" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (f + g x)^m (A + B log(e ((a + b x)/(c + d x))^n)), when g (m + 1) ≠ 0 and n ≠ 0 -/
def rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n"))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .ne (.var "m") (.int (-1)), .ne (.var "m") (.int (-2)),
    .ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9152
  description := "∫ (f + g x)^m (A + B log(e ((a + b x)/(c + d x))^n)), when g (m + 1) ≠ 0 and n ≠ 0"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:13" "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#13"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.sampleAssignment := by
    norm_num [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.sampleAssignment "x" w) rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate rfl rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate] at hi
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

def Section03_02_01.conditionUpperBIsZero : Condition := .eq (.var "B") (.int 0)

def rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase : CalculusRule := { rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate with
  id := rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.id ++ "ConstantLogCase"
  conditions := rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.conditions ++ [Section03_02_01.conditionUpperBIsZero] }

theorem rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase.conditions rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.body rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.result rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.integrals
  intro env guards t source
  have hc (g : Condition) (hg : g ∈ rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.conditions) := guards g (List.mem_append_left _ hg)
  have extra := guards Section03_02_01.conditionUpperBIsZero (by simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase])
  simp [Section03_02_01.conditionUpperBIsZero,Condition.Holds,Defined,eval,FieldInterpretation.complex] at extra
  change ∀ᶠ z in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" z) rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.body at source
  have hF := source

  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by normalise [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN0
  have hN1 := hc (.ne (.var "n") (.int 0)) (by normalise [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN1
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_m] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (i : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hi0 : i ≠ 0 := by intro h; apply hN1; rw [h_n, h]; simp
  have hBne : ∀ w, env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ i ≠ 0 → (env "a" + env "b" * w) ≠ 0 := by
    intro w h h0
    rw [h0, zero_mul, zero_zpow i hi0, mul_zero] at h
    exact h rfl
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.body →
      (k < 0 → ¬(env "f" + env "g" * w) = 0) ∧ ¬(env "c" + env "d" * w) = 0 ∧ env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ i ≠ 0 := by
    intro w h
    normalise [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hm1] at h
    exact ⟨h.1,h.2.1.1,mul_ne_zero h.2.2.1 h.2.2.2⟩
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    normalise [Defined, eval, FieldInterpretation.complex, hk_m, e1, hm1]
    exact ⟨fun h => h1 (by omega), hBne w h3, h2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    normalise [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithIntegralValues, hk_n, e1, hm1, hN0]
    exact ⟨fun h => h1 (by omega), ⟨h2', fun _ => ⟨hBne w h3, h2'⟩⟩, mul_ne_zero_iff.mp h3⟩
  · simp only [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hF0, hC0, hpos⟩ := hD t hF.self_of_nhds
    have hFk : (env "f" + env "g" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hF0 h)
      · exact Or.inr (by omega)
    have hK : (k:ℂ)+1≠0 := by simpa [h_m] using hN0.2
    have hp := Section03.hasDerivAt_linear_power_primitive (env "f") (env "g") (env "A") t k hFk hN0.1 hK
    simpa [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate,eval,FieldInterpretation.complex,assignmentWithIntegralValues,e1,hk_m,hk_n,hm1,extra,h_m] using hp

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.conditions rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.body rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.result rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN0
  have hN1 := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN1
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hi0 : i ≠ 0 := by intro h; apply hN1; rw [h_n, h]; simp
  have hBne : ∀ w, 0 < env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ i → (env "a" + env "b" * w) ≠ 0 := by
    intro w h h0
    rw [h0, zero_mul, zero_zpow i hi0, mul_zero] at h
    exact lt_irrefl 0 h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.body →
      (k < 0 → ¬(env "f" + env "g" * w) = 0) ∧ ¬(env "c" + env "d" * w) = 0 ∧ 0 < env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ i := by
    intro w h
    simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1] at h
    first | exact ⟨h.1, h.2.1.1, h.2.2⟩ | exact ⟨h.1, h.2.1, h.2.2⟩ | tauto
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hk_m, e1, hm1]
    first | exact ⟨fun h => h1 (by omega), hBne w h3, h2'⟩ | exact ⟨fun h => h1 (by omega), mul_ne_zero (hBne w h3) h2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_n, e1, hm1, hN0]
    exact ⟨fun h => h1 (by omega), ⟨h2', fun _ => ⟨hBne w h3, h2'⟩⟩, h3⟩
  · simp only [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hF0, hC0, hpos⟩ := hD t hF.self_of_nhds
    have hA0 := hBne t hpos
    have hFk : (env "f" + env "g" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hF0 h)
      · exact Or.inr (by omega)
    have hFk1 : (env "f" + env "g" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hFk with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.result) =
        fun w => (env "f" + env "g" * w) ^ (k + 1) * (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ i)) * (env "g" * (env "m" + 1))⁻¹ +
          -1 * env "B" * env "n" * (env "b" * env "c" + -1 * env "a" * env "d") * (env "g" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_n, e1, hm1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hFd : HasDerivAt (fun w => (env "f" + env "g" * w)) (env "g") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
    have hAd : HasDerivAt (fun w => (env "a" + env "b" * w)) (env "b") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
    have hCd : HasDerivAt (fun w => (env "c" + env "d" * w)) (env "d") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
    have hQ := hAd.mul (hCd.inv hC0)
    have hFp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hFk1) hFd
    have hL := (Toolkit.hasDerivAt_log_monomial (env "e") ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) i hpos).comp t hQ
    have hΛ := (hL.const_mul (env "B")).const_add (env "A")
    refine (((hFp.mul hΛ).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n, e1, hm1]
    rw [Toolkit.real_zpow_succ_of _ _ hFk]
    simp only [h_m, h_n] at *
    try casesm* _ ∧ _
    field_simp
    ring

end

section
open OSR OSR.Calculus

/-- integration.rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase.conditions rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase.body rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase.result rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.conditions rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.body rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.result rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.integrals from rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction.conditions rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction.body rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction.result rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "A" = A, env "B" = B, env "e" = e,
      env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "d" = d, env "mn" = mn at *
  obtain ⟨hq1, H1, H2, -, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : mn = -n := by linear_combination hq1
  obtain ⟨H11, ⟨H12, H13⟩, H14⟩ := hF
  have hpn := L.shift (v := c + d * x) (e := n) (r := (P.pow (c + d * x) (-n))⁻¹) (-1) 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_zero, mul_one])
  simp only [hpn.2, inv_inv]
  have hp1 := L.shift (v := f + g * x) (e := m + 1) (r := P.pow (f + g * x) m * (f + g
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := m + 1 + -1) (r := P.pow (f + g * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x) (e := n + -1) (r := P.pow (a + b * x) n * (a + b
      * x)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := n) (r := (P.pow (c + d * x) (-n))⁻¹) (-1) 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + -1) (r := (P.pow (c + d * x) (-n))⁻¹ * (c + d
      * x)⁻¹) (-1) (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp5.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : g * (m + 1) ≠ 0 := by
    rw [show g * (m + 1) = g * (m + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨hp1.1, mul_ne_zero ((L.pow.ne_zero _ _ H12)) ((L.pow.ne_zero _ _ H13))⟩, ⟨⟨⟨⟨hp1.1,
      ⟨H12, hp4.1, inv_ne_zero (right_ne_zero_of_mul (lc.ln_ne _ H14))⟩, H14⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H14 rfl⟩, ?_⟩
  have hx1 : P.pow (a + b * x) n ≠ 0 := (L.pow_ne H12)
  have hx2 : P.pow (c + d * x) (-n) ≠ 0 := (L.pow_ne H13)
  have hx3 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f + g * x) m = X1 at *
  generalize P.pow (a + b * x) n = X2 at *
  generalize P.pow (c + d * x) (-n) = X3 at *
  generalize I.ln (e * X2 * X3) = X4 at *
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

end

end OSR.Rubi
