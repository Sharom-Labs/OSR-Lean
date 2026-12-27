module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03.Lemmas
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.MonomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.sampleAssignment (s : String) : ℂ := if s="a" ∨ s="c" ∨ s="n" ∨ s="e" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction with NeQ[a, 0]; NeQ[n, 0] -/
def rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "n"))) (.pow (.var "a") (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.int 1) (.pow (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q"))))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "n", "q"]
  conditions := [.eq (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.var "q"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9153
  description := "rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction with NeQ[a, 0]; NeQ[n, 0]"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:23" "3 Logarithms/3.5 Miscellaneous logarithms.m#23"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.sampleAssignment := by
    norm_num [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.sampleAssignment "x" w) rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate rfl rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := -(p.2 * p.1⁻¹) + (p.1 + 1) * k "I1"
    have eq := eq_across_log_cut_of_continuous P (by dsimp [P]; fun_prop (disch := norm_num)) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate] at hi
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

def Section03_05.conditionEIsZero : Condition := .eq (.var "e") (.int 0)

def rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase : CalculusRule := { rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate with
  id := rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.id ++ "ConstantLogCase"
  conditions := rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.conditions ++ [Section03_05.conditionEIsZero] }

theorem rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase.conditions rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.body rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.result rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.integrals
  intro env guards t source
  have hc (g : Condition) (hg : g ∈ rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.conditions) := guards g (List.mem_append_left _ hg)
  have extra := guards Section03_05.conditionEIsZero (by simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase])
  simp [Section03_05.conditionEIsZero,Condition.Holds,Defined,eval,FieldInterpretation.complex] at extra
  change ∀ᶠ z in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" z) rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.body at source
  have hF := source

  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have heq := hc (.eq (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.var "q"))) (.int 0)) (by normalise [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate])
  normalise [Condition.Holds, Defined, eval] at heq
  have hN0 := hc (.ne (.var "a") (.int 0)) (by normalise [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN0
  have hN1 := hc (.ne (.var "n") (.int 0)) (by normalise [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN1
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_n] at h
  have h_n : env "n" = (i : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_q : intValue? (env "q") with _ | s
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_n, hk_q] at h
  have h_q : env "q" = (s : ℂ) := (intValue?_eq_some_iff _ _).1 hk_q
  have hi0 : i ≠ 0 := by intro h; apply hN1; rw [h_n, h]; simp
  have hw0 : ∀ w : ℂ, env "c" * w ^ i ≠ 0 → w ≠ 0 := by
    intro w h h0
    rw [h0, zero_zpow i hi0, mul_zero] at h
    exact h rfl
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.body →
      env "c" * w ^ i ≠ 0 ∧ (s < 0 → ¬Complex.log (env "c" * w ^ i) = 0) ∧ ¬(env "a" * w + env "b" * Complex.log (env "c" * w ^ i) ^ s) = 0 := by
    intro w h
    normalise [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hk_n, hk_q, hm1, h2] at h
    grind
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    normalise [Defined, eval, FieldInterpretation.complex, hk_n, hk_q, hm1]
    exact ⟨⟨⟨fun _ => hw0 w h1, mul_ne_zero_iff.mp h1⟩, h2'⟩, hw0 w h1, h3⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    normalise [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithIntegralValues, hk_n, hk_q, hm1, hN0]
    exact ⟨⟨fun _ => hw0 w h1, mul_ne_zero_iff.mp h1⟩, ⟨⟨fun _ => hw0 w h1, mul_ne_zero_iff.mp h1⟩, h2'⟩, h3⟩
  · simp only [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hpos, hL0', hU0⟩ := hD t hF.self_of_nhds
    have hd : env "d"=0 := by simpa [extra] using heq
    simpa [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate,eval,assignmentWithIntegralValues,FieldInterpretation.complex,hd,extra,hk_q,hk_n,h2,hm1] using (hasDerivAt_const t (0:ℂ))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.conditions rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.body rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.result rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have heq := hc (.eq (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.var "q"))) (.int 0)) (by simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at heq
  have hN0 := hc (.ne (.var "a") (.int 0)) (by simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN0
  have hN1 := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN1
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_n] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_q : intValue? (env "q") with _ | s
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_n, hk_q] at h
  have h_q : env "q" = (s : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  have hi0 : i ≠ 0 := by intro h; apply hN1; rw [h_n, h]; simp
  have hw0 : ∀ w : ℝ, 0 < env "c" * w ^ i → w ≠ 0 := by
    intro w h h0
    rw [h0, zero_zpow i hi0, mul_zero] at h
    exact lt_irrefl 0 h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.body →
      0 < env "c" * w ^ i ∧ (s < 0 → ¬Real.log (env "c" * w ^ i) = 0) ∧ ¬(env "a" * w + env "b" * Real.log (env "c" * w ^ i) ^ s) = 0 := by
    intro w h
    simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hk_n, hk_q, hm1, h2, -Real.log_eq_zero] at h
    exact ⟨h.1.2, h.2.1.2, h.2.2⟩
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hk_n, hk_q, hm1, -Real.log_eq_zero]
    exact ⟨⟨⟨fun _ => hw0 w h1, h1⟩, h2'⟩, hw0 w h1, h3⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_n, hk_q, hm1, hN0, -Real.log_eq_zero]
    exact ⟨⟨fun _ => hw0 w h1, h1⟩, ⟨⟨fun _ => hw0 w h1, h1⟩, h2'⟩, h3⟩
  · simp only [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hpos, hL0', hU0⟩ := hD t hF.self_of_nhds
    have ht0 := hw0 t hpos
    have hL0 : Real.log (env "c" * t ^ i) ≠ 0 ∨ 0 ≤ s := by
      by_cases h : s < 0
      · exact Or.inl (hL0' h)
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") (1 * (t * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk_n, hk_q, hm1]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.body = (env "d" + env "e" * Real.log (env "c" * t ^ i)) * ((env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s) ^ 2)⁻¹ := by
      simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, hk_n, hk_q, hm1, h2]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.result) =
        fun w => -1 * env "e" * Real.log (env "c" * w ^ i) * (env "a" * (env "a" * w + env "b" * Real.log (env "c" * w ^ i) ^ s))⁻¹ + (env "d" + env "e" * env "n") * (env "a")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_n, hk_q, hm1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hL := Toolkit.hasDerivAt_log_monomial (env "c") t i hpos
    have hLq := HasDerivAt.comp t (hasDerivAt_zpow s _ hL0) hL
    have hU : HasDerivAt (fun w => (env "a" * w + env "b" * Real.log (env "c" * w ^ i) ^ s)) (env "a" * 1 + env "b" * ((s : ℝ) * Real.log (env "c" * t ^ i) ^ (s - 1) * ((i : ℝ) / t))) t :=
      ((hasDerivAt_id' t).const_mul (env "a")).add (hLq.const_mul (env "b"))
    have hAU0 : env "a" * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s) ≠ 0 := mul_ne_zero hN0 hU0
    have hInv := (hU.const_mul (env "a")).inv hAU0
    have hT1 := hL.const_mul (-1 * env "e")
    refine ((hT1.mul hInv).add (hΦ'.const_mul _)).congr_deriv ?_
    have k1 : (s : ℝ) * Real.log (env "c" * t ^ i) ^ (s - 1) * Real.log (env "c" * t ^ i) = (s : ℝ) * Real.log (env "c" * t ^ i) ^ s := by
      rcases em (s = 0) with h0 | h0
      · subst h0; simp
      · have h' : Real.log (env "c" * t ^ i) ≠ 0 ∨ 0 ≤ s - 1 := by
          by_cases h : s < 0
          · exact Or.inl (hL0' h)
          · exact Or.inr (by omega)
        rw [show Real.log (env "c" * t ^ i) ^ s = Real.log (env "c" * t ^ i) ^ (s - 1) * Real.log (env "c" * t ^ i) by rw [← Toolkit.real_zpow_succ_of _ _ h', sub_add_cancel]]
        ring
    have hUU : (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s) * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s)⁻¹ = 1 := mul_inv_cancel₀ hU0
    have haa : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ hN0
    have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    have r2 : ((env "a" * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s)) ^ 2)⁻¹ = (env "a")⁻¹ ^ 2 * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s)⁻¹ ^ 2 := by rw [mul_pow, mul_inv, inv_pow, inv_pow]
    have r1 : (env "a" * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s))⁻¹ = (env "a")⁻¹ * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s)⁻¹ := mul_inv _ _
    have r3 : (t * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s))⁻¹ = t⁻¹ * (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s)⁻¹ := mul_inv _ _
    have r4 : ((env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s) ^ 2)⁻¹ = (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s)⁻¹ ^ 2 := (inv_pow _ _).symm
    simp only [div_eq_mul_inv, Pi.inv_apply]
    rw [r2, r1, r3, r4]
    generalize (env "a" * t + env "b" * Real.log (env "c" * t ^ i) ^ s)⁻¹ = ui at hUU ⊢
    generalize (env "a")⁻¹ = ai at haa ⊢
    generalize t⁻¹ = ti at htt ⊢
    generalize Real.log (env "c" * t ^ i) ^ (s - 1) = M at k1 ⊢
    generalize Real.log (env "c" * t ^ i) ^ s = Lq at k1 hUU ⊢
    generalize Real.log (env "c" * t ^ i) = Lg at k1 ⊢
    simp only [h_n, h_q] at heq ⊢
    linear_combination (env "a" * ai ^ 2 * env "b" * env "e" * (i : ℝ) * ti * ui ^ 2) * k1 + (ui * (ai * ti - ui)) * heq +
      (env "e" * (i : ℝ) * (s : ℝ) * ui * ai * ti) * hUU +
      (env "e" * ui ^ 2 * (Lg * env "a" * ai + Lg + Lq * ai * env "b" * (i : ℝ) * (s : ℝ) * ti) - env "e" * (i : ℝ) * (s : ℝ) * ui ^ 2 * t * ti) * haa +
      (-env "e" * (i : ℝ) * (s : ℝ) * ui ^ 2) * htt

end

section
open OSR OSR.Calculus

/-- integration.rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase.conditions rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase.body rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase.result rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.conditions rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.body rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.result rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.integrals from rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.5 #23: rewriting as another integral. -/
theorem rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.conditions
      rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.body rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.result
      rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬a * x + b * P.pow (I.ln (c * P.pow x (n))) (q) = 0 ∨
    P.powDefined (x * (a * x + b * P.pow (I.ln (c * P.pow x n)) q)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬a = 0 ∧ ¬a * x + b * P.pow (I.ln (c * P.pow x (n))) (q) = 0 ∨
    P.powDefined (a * (a * x + b * P.pow (I.ln (c * P.pow x n)) q)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).fun_mul (((((hasDerivAt_id' t).const_mul _).fun_add
    ((K.hasDerivAt_comp_div (f := fun v => I.ln (c * P.pow v n)) hbe.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _)).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1
  generalize P.pow (I.ln (c * P.pow t n)) q = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W2 at *
  generalize hz6 : (a * t + b * W1) ^ 2 = z6 at *
  field_simp
  subst hz6
  grind

theorem rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate_holds_real : rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.5 #23: rewriting as another integral. -/
theorem rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase.conditions
      rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase.body rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase.result
      rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase.integrals := by
  intro env hcs t hF
  simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase, rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "ConditionHoldsWithPowers" = ConditionHoldsWithPowers, env "Lp38Algebra" = Lp38Algebra, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "e" = e, env "env" = env, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hn2, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬a * x + b * P.pow (I.ln (c * P.pow x (n))) (q) = 0 ∨
    P.powDefined (x * (a * x + b * P.pow (I.ln (c * P.pow x n)) q)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬a = 0 ∧ ¬a * x + b * P.pow (I.ln (c * P.pow x (n))) (q) = 0 ∨
    P.powDefined (a * (a * x + b * P.pow (I.ln (c * P.pow x n)) q)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).fun_mul (((((hasDerivAt_id' t).const_mul _).fun_add
    ((K.hasDerivAt_comp_div (f := fun v => I.ln (c * P.pow v n)) hbe.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _)).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1
  generalize P.pow (I.ln (c * P.pow t n)) q = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W2 at *
  generalize hz6 : (a * t + b * W1) ^ 2 = z6 at *
  field_simp
  subst hz6
  grind

theorem rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase_holds_real : rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase.HoldsForAllExponents .real :=
  rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerateConstantLogCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

end OSR.Rubi
