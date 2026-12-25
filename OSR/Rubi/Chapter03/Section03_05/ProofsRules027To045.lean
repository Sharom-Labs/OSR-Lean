module

public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Rubi.Chapter03.Section03_05.RuleLemmas
public import OSR.Toolkit.General
public import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter03.Section03_05.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.sampleAssignment (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="d" ∨ s="e" ∨ s="n" ∨ s="q" then 1 else 0

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction with NeQ[Multiply[b, n, q, Add[p, 1]], 0]; NeQ[Multiply[b, n, q], 0] (numerically checked) -/
def rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q")))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int 0)]
  priority := 9020
  description := "rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction with NeQ[Multiply[b, n, q, Add[p, 1]], 0]; NeQ[Multiply[b, n, q], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:21" "3 Logarithms/3.5 Miscellaneous logarithms.m#21"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.sampleAssignment := by
    norm_num [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.sampleAssignment "x" w) rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate rfl rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.2 + (p.1 + 1) * k "I1"
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate] at hi
    subst i
    rfl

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

def Section03_05.conditionEIsZeroDuplicate : Condition := .eq (.var "e") (.int 0)

def rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase : CalculusRule := { rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate with
  id := rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.id ++ "ConstantLogCase"
  conditions := rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.conditions ++ [Section03_05.conditionEIsZeroDuplicate] }

theorem rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase.conditions rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.body rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.result rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.integrals
  intro env guards t source
  have hc (g : Condition) (hg : g ∈ rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.conditions) := guards g (List.mem_append_left _ hg)
  have extra := guards Section03_05.conditionEIsZeroDuplicate (by simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase])
  simp [Section03_05.conditionEIsZeroDuplicate,Condition.Holds,Defined,eval,FieldInterpretation.complex] at extra
  change ∀ᶠ z in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" z) rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.body at source
  have hF := source

  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : (env "b" * env "n" * env "q" * (env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by normalise [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : (env "b" * env "n" * env "q") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int 0)) (by normalise [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrq : env "r" = env "q" + -1 * 1 := by
    have h := hc (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by normalise [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkp : intValue? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkp] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkp, hkq] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkp, hkq, hkn] at h
  rcases hkr : intValue? (env "r") with _ | rr
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkp, hkq, hkn, hkr] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hkm
  have h_p : env "p" = (i : ℂ) := (intValue?_eq_some_iff _ _).1 hkp
  have h_q : env "q" = (l : ℂ) := (intValue?_eq_some_iff _ _).1 hkq
  have h_n : env "n" = (j : ℂ) := (intValue?_eq_some_iff _ _).1 hkn
  have h_r : env "r" = (rr : ℂ) := (intValue?_eq_some_iff _ _).1 hkr
  have hrr : rr = l - 1 := by
    have : (rr : ℂ) = (l : ℂ) - 1 := by rw [← h_r, ← h_q, hrq]; ring
    exact_mod_cast this
  subst hrr
  have e1 : intValue? (env "p" + 1) = some (i + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : intValue? (env "m" + -1 * 1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have e2' : intValue? (env "m" + -1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.body →
      w ≠ 0 ∧ env "c" * w ^ j ≠ 0 ∧ (l < 1 → Complex.log (env "c" * w ^ j) ≠ 0) ∧ (i < 0 → (env "a" * w ^ k + env "b" * Complex.log (env "c" * w ^ j) ^ l) ≠ 0) := by
    intro w h
    normalise [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkp, hkq, hkn, hkr, hm1] at h
    grind
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i' hi' => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi'
    subst hi'
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    normalise [Defined, eval, FieldInterpretation.complex, hkm, hkq, hkn, e2, e2', h1, h2]
    exact ⟨fun h => h3 (by omega), i, hkp, h4⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    normalise [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithIntegralValues, hkm, hkq, hkn, e1, hm1, h1, h2]
    exact ⟨⟨⟨fun h => h3 (by omega), fun h => h4 (by omega)⟩, hW1'⟩, hW2'⟩
  · simp only [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨ht0, hc0, hL1, hS0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (k - 1) * (env "a" * t ^ k + env "b" * Complex.log (env "c" * t ^ j) ^ l) ^ i) t := by
      convert hΦ using 1
      normalise [eval, FieldInterpretation.complex, hkm, hkq, hkn, hkp, e2, e2']
    have coef : env "b"*env "d"*env "n"*env "q" * ((env "q")⁻¹*((env "n")⁻¹*(env "b")⁻¹))=env "d" := by
      field_simp [hW2'.1.1,hW2'.1.2,hW2'.2]
    have powstep : t^k*t⁻¹=t^(k-1) := by rw [sub_eq_add_neg, zpow_add₀ ht0]; simp
    have deriv := hΦ'.const_mul (env "d")
    convert deriv using 1
    · funext w
      normalise [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate,eval,FieldInterpretation.complex,assignmentWithIntegralValues,extra,hm1,coef]
    · normalise [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate,eval,FieldInterpretation.complex,extra,hkm,hkn,hkq,hkp,hkr,hm1]
      linear_combination env "d" * (env "a"*t^k+env "b"*Complex.log (env "c"*t^j)^l)^i * powstep

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

def rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate"; legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:20"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "e") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "r")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "b") (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "m", "n", "p", "q", "r"]
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 3870
  description := "RUBI 3.5 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.5 Miscellaneous logarithms:20" "3 Logarithms/3.5 Miscellaneous logarithms.m#20"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_add_one _root_.OSR.Toolkit.intValue_complex_intCast
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit
open OSR.Toolkit

/-- The nonzero denominator in the parent implies that e=0 also forces d=0. -/
def rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase : CalculusRule := { rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate with
  id := rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.id ++ "ZeroScaleCase"
  conditions := rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions ++ [.eq (.var "e") (.int 0)] }

theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase_holds_complex_integer_exponents : rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.Holds .complex := by
  intro env guards t source
  have he := guards (.eq (.var "e") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase])
  have hg := guards _ (show rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions[3]! ∈ rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.conditions by
    simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase,rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate])
  have hrel := guards _ (show rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions[2]! ∈ rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.conditions by
    simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase,rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate])
  norm_num [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex] at he hg hrel
  have hd : env "d" = 0 := by simp [he,hg.1.1.1,hg.1.1.2,hg.1.2] at hrel; tauto
  constructor
  · filter_upwards [source] with z hz
    rcases hp : intValue? (env "p") with _ | k
    · simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase,rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate,Defined,eval,FieldInterpretation.complex,hp] at hz
    have hu := Section03_05.complex_intValue_add_one hp
    simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase,rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate,Defined,eval,FieldInterpretation.complex,hp,hu] at hz ⊢
    grind
  · simpa [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase,rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate,eval,FieldInterpretation.complex,he,hd] using
      (hasDerivAt_const t (0:ℂ))

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem Section03_05.weightedRecurrenceStep_power_of_log_exchange (I : FieldInterpretation K) (nonzero : ∀ x, I.lnDefined x → x≠0)
    (law : ∀ f u a (n m : ℤ), I.lnDefined f → I.lnDefined u →
      a*I.ln u=n → a*I.ln f=m → f^n=u^m) :
    WeightedRecurrenceStep I logarithmSwapRepairedRule.conditions logarithmSwapRepairedRule.body logarithmSwapRepairedRule.integrals[0].2 (.int 1) := by
  intro env guards x u src
  have guard := guards (.int (aTimesLogarithmOfVariable "f")) (by simp [logarithmSwapRepairedRule])
  simp [Condition.Holds,Defined,eval] at guard
  rcases hm : I.toInt? (env "a"*I.ln (env "f")) with _|m
  · simp [hm] at guard
  rcases hn : I.toInt? (env "a"*I.ln u) with _|n
  · simp [logarithmSwapRepairedRule,rubi03_05Rule041ExpOfLogOfFunctionRewriting,Defined,eval,assignmentWithUAndX,hn] at src
  simp [logarithmSwapRepairedRule,rubi03_05Rule041ExpOfLogOfFunctionRewriting,Defined,eval,assignmentWithUAndX,hn] at src
  have eq := law (env "f") u (env "a") n m guard.1 src.1 ((I.toInt?_eq ..).1 hn) ((I.toInt?_eq ..).1 hm)
  simpa [logarithmSwapRepairedRule,rubi03_05Rule041ExpOfLogOfFunctionRewriting,Defined,eval,assignmentWithUAndX,hm,hn,guard.1,nonzero _ src.1] using eq

theorem Section03_05.complex_zpow_eq_zpow_of_mul_log (f u a : ℂ) (n m : ℤ) (hf : f≠0) (hu : u≠0)
    (hn : a*Complex.log u=n) (hm : a*Complex.log f=m) : f^n=u^m := by
  simpa [hn,hm] using complex_cpow_mul_log_comm f u a hf hu

/-- `rubi03_05Rule041ExpOfLogOfFunctionRewritingNondegenerate`, stated through its shared definition. -/
def rubi03_05Rule041ExpOfLogOfFunctionRewritingNondegenerate : CalculusRule := { logarithmSwapRepairedRule with id := "integration.rubi03_05Rule041ExpOfLogOfFunctionRewritingNondegenerate" }

theorem rubi03_05Rule041ExpOfLogOfFunctionRewritingNondegenerate_holds_complex_integer_exponents : rubi03_05Rule041ExpOfLogOfFunctionRewritingNondegenerate.Holds .complex := by
  show logarithmSwapRepairedRule.Holds .complex
  exact rewriting_holds_of_weighted_recurrence
    (Section03_05.weightedRecurrenceStep_power_of_log_exchange .complex (fun _ h => h) Section03_05.complex_zpow_eq_zpow_of_mul_log)

theorem rubi03_05Rule041ExpOfLogOfFunctionRewritingNondegenerate_holds_real_integer_exponents : rubi03_05Rule041ExpOfLogOfFunctionRewritingNondegenerate.Holds .real := by
  show logarithmSwapRepairedRule.Holds .real
  exact rewriting_holds_of_weighted_recurrence (Section03_05.weightedRecurrenceStep_power_of_log_exchange .real (fun _ h => h.ne') (by
  intro f u a n m hf hu hn hm
  change 0<f at hf
  change 0<u at hu
  change a*Real.log u=n at hn
  change a*Real.log f=m at hm
  apply Complex.ofReal_injective
  push_cast
  apply Section03_05.complex_zpow_eq_zpow_of_mul_log (f:ℂ) (u:ℂ) (a:ℂ) n m (by exact_mod_cast hf.ne') (by exact_mod_cast hu.ne')
  · rw [← Complex.ofReal_log hu.le];exact_mod_cast hn
  · rw [← Complex.ofReal_log hf.le];exact_mod_cast hm))

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem Section03_05.log_swap_not_holds_of_half_logarithm (I : FieldInterpretation K) (F : K) (h1 : I.lnDefined 1 ∧ I.ln 1=0)
    (logF : I.ln F=1/2) : ¬ ReductionHolds I "x" rubi03_05Rule041ExpOfLogOfFunctionRewriting.conditions rubi03_05Rule041ExpOfLogOfFunctionRewriting.body rubi03_05Rule041ExpOfLogOfFunctionRewriting.result rubi03_05Rule041ExpOfLogOfFunctionRewriting.integrals := by
  intro valid
  have zero := I.toInt?_cast 0
  have base : F ≠ 1 := by
    rintro rfl
    simp [h1.2] at logF
  have dom : ∀ᶠ z in 𝓝 (0:K), Defined I (Function.update (Toolkit.sampleOnesWithGivenF F) "x" z) rubi03_05Rule041ExpOfLogOfFunctionRewriting.body := by
    filter_upwards with z
    simpa [rubi03_05Rule041ExpOfLogOfFunctionRewriting,Toolkit.sampleOnesWithGivenF,Defined,eval,h1.1,h1.2] using
      (show ∃ n : ℤ, I.toInt? (0:K)=some n ∧ (n<0 → F≠0) from ⟨0,by simpa using zero,by omega⟩)
  have res := (valid (Toolkit.sampleOnesWithGivenF F) (by simp [rubi03_05Rule041ExpOfLogOfFunctionRewriting,Toolkit.sampleOnesWithGivenF,Condition.Holds, Defined, eval,base]) 0 dom).1 ("I1",Toolkit.variableToThePowerATimesLogarithm "u" "f") (by simp [rubi03_05Rule041ExpOfLogOfFunctionRewriting])
  obtain ⟨_,n,hn⟩ := Toolkit.exponent_integer_necessary_for_log_swap I (Toolkit.sampleOnesWithGivenF F) 0 res.self_of_nhds
  have eq := (I.toInt?_eq ..).1 hn
  simp [eval,Toolkit.sampleOnesWithGivenF,logF] at eq
  have doubled : (1:K)=((2*n:ℤ):K) := by push_cast;linear_combination 2*eq
  have bad : (1:ℤ)=2*n := by exact_mod_cast doubled
  omega

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi03_05Rule041ExpOfLogOfFunctionRewriting_not_holds_real_integer_exponents : ¬ rubi03_05Rule041ExpOfLogOfFunctionRewriting.Holds .real := Section03_05.log_swap_not_holds_of_half_logarithm .real (Real.exp (1/2))
  (by norm_num [FieldInterpretation.real]) (by simp [FieldInterpretation.real])

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi03_05Rule041ExpOfLogOfFunctionRewriting_not_holds_complex_integer_exponents : ¬ rubi03_05Rule041ExpOfLogOfFunctionRewriting.Holds .complex := Section03_05.log_swap_not_holds_of_half_logarithm .complex ((Real.exp (1/2):ℝ):ℂ)
  (by norm_num [FieldInterpretation.complex]) (by
    change Complex.log ((Real.exp (1/2):ℝ):ℂ)=1/2
    rw [← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
    norm_num)

theorem Section03_05.log_swap_applies_with_integrand_one (I : FieldInterpretation K) (h1 : I.lnDefined 1 ∧ I.ln 1=0) :
    ∃ env : String → K, (∀ c∈Toolkit.logarithmSwapRepairedRule.conditions,c.Holds I env) ∧
      (∀ᶠ z in 𝓝 (0:K), Defined I (Function.update env "x" z) Toolkit.logarithmSwapRepairedRule.body) ∧
      eval I env Toolkit.logarithmSwapRepairedRule.body=1 := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  refine ⟨fun _ => 1,?_,?_,?_⟩
  · simp [Toolkit.logarithmSwapRepairedRule,rubi03_05Rule041ExpOfLogOfFunctionRewriting,Condition.Holds,Defined,eval,h1.1,h1.2,zero]
  · filter_upwards with z
    simp [Toolkit.logarithmSwapRepairedRule,rubi03_05Rule041ExpOfLogOfFunctionRewriting,Defined,eval,h1.1,h1.2,zero]
  · simp [Toolkit.logarithmSwapRepairedRule,rubi03_05Rule041ExpOfLogOfFunctionRewriting,eval,h1.2,zero]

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
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_holds_real_integer_exponents : rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.body rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.result
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real _ _ ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  rcases hq : FieldInterpretation.real.toInt? (env "q") with _ | q
  · have h := hF.self_of_nhds
    trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, hq] at h
  have eq := (FieldInterpretation.real.toInt?_eq _ _).mp hq
  rcases hr : FieldInterpretation.real.toInt? (env "r") with _ | r
  · have h := hF.self_of_nhds
    trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, hr] at h
  have er := (FieldInterpretation.real.toInt?_eq _ _).mp hr
  have intN3 : FieldInterpretation.real.toInt? (-3:ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : FieldInterpretation.real.toInt? (-2:ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0:ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3:ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4:ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : FieldInterpretation.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u1 : FieldInterpretation.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : FieldInterpretation.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "q" + (-1))) = some (q - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [eq]; castExponent)
  have u4 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g0 := hc (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g0
  have hrq : r = q - 1 := by
    have hr : (r:ℝ) = q-1 := by rw [← er, ← eq]; linarith
    exact_mod_cast hr
  have g1 := hc (.ne (.var "p") (.int (-1))) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g1
  have g2 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g2
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at g3
  have hd := hF.self_of_nhds
  trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4] at hd
  have hlog : 0 < ((env "c" * ((t) ^ (n)))) := by
    change FieldInterpretation.real.lnDefined _; clear * - hd; tauto
  have hnzlog : ((env "c" * ((t) ^ (n)))) ≠ 0 := ne_of_gt hlog
  have hoklog : DerivativeLaws.real.lnOk ((env "c" * ((t) ^ (n)))) := hlog
  have logLeft := (mul_ne_zero_iff.mp hnzlog).1
  have logRight := (mul_ne_zero_iff.mp hnzlog).2
  have ht : t ≠ 0 := by clear * - hd; tauto
  have src0 : m<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → (t)≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : (t)≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have src3 : p<0 → (((env "a" * ((t) ^ (m))) + (env "b" * ((FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))) ^ (q))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd3S5 : (p + 1)<0 → (((env "a" * ((t) ^ (m))) + (env "b" * ((FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))) ^ (q)))))≠0 := by
    intro h
    negativeDomain src3
  have od3S5 : (((env "a" * ((t) ^ (m))) + (env "b" * ((FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))) ^ (q)))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd3S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd3S5 od3S5
  have src4 : q<0 → (FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd4S4 : q<0 → (FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))≠0 := by
    intro h
    negativeDomain src4
  have od4S4 : (FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))≠0 ∨ 0 ≤ q := by by_cases h : q<0; exact Or.inl (nd4S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd4S4 od4S4
  have sinhDef (x : ℝ) : FieldInterpretation.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : FieldInterpretation.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef])
  · trigSimp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, hq, hr, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, sinhDef, coshDef, derivativeExpr]
    rw [hrq]
    generalize (((env "a" * ((t) ^ (m))) + (env "b" * ((FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))) ^ (q)))))^p = P
    have wm := cast_succ_mul_zpow_succ (t) (m-1)
    rw [show m-1+1=m by omega, ← em] at wm
    have wn := cast_succ_mul_zpow_succ (t) (n-1)
    rw [show n-1+1=n by omega, ← en] at wn
    generalize t^(m-1) = M0 at wm ⊢
    generalize t^m = M at wm ⊢
    generalize t^(n-1) = N0 at wn ⊢
    generalize t^n = N at wn hnzlog logRight ⊢
    generalize (FieldInterpretation.real.ln (env "c"*N))^(q-1) = L0 at ⊢
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- counterexample: The source admits a neighbourhood crossing the principal logarithm cut. The result is discontinuous there, as witnessed by OSR.NextMisc.rubi35r20Nondeg_counterexample_complex. -/
theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.Holds .complex := by
  show ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.body rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.result
  let env : String → ℂ := fun s => if s="b" ∨ s="e" ∨ s="c" ∨ s="n" ∨ s="q" then 1 else 0
  have in1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  intro rule
  have guards : ∀ g ∈ rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions, g.Holds FieldInterpretation.complex env := by
    norm_num [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, env, in1, i0, i1, i2]
  have nonzero : ∀ᶠ w in 𝓝 (-1 : ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hdom : ∀ᶠ w in 𝓝 (-1 : ℂ), Defined FieldInterpretation.complex (Function.update env "x" w) rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.body := by
    filter_upwards [nonzero] with w hw
    norm_num [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, env, in1, i0, i1, i2, hw]
  have hc := (rule env guards (-1) hdom).2.continuousAt
  apply CalculusAudit.not_continuousAt_log_of_neg_real (z := -1) (by norm_num) (by norm_num)
  simpa [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, eval, FieldInterpretation.complex, env, in1, i0, i1, i2] using hc

end

section
open OSR OSR.Calculus

/-- integration.rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase_holds_real_integer_exponents : rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.conditions rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.body rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.result
  intro env hc t hF
  exact (show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.body rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.result from rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.5 #21** with `b n q (p + 1) ≠ 0` and `r = q - 1`, over ℝ: `d/dx (a xᵐ + b log(c xⁿ)^q)
= a m xᵐ⁻¹ + b q n log(c xⁿ)^(q-1)/x`. -/
theorem rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate_holds_real_integer_exponents : rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.conditions rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.body
    rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.result rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : (env "b" * env "n" * env "q" * (env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : (env "b" * env "n" * env "q") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.int 0)) (by simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrq : env "r" = env "q" + -1 * 1 := by
    have h := hc (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkq] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkq, hkn] at h
  rcases hkr : intValue? (env "r") with _ | rr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkq, hkn, hkr] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have h_p : env "p" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have h_q : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have h_r : env "r" = (rr : ℝ) := (intValue?_eq_some_iff _ _).1 hkr
  have hrr : rr = l - 1 := by
    have : (rr : ℝ) = (l : ℝ) - 1 := by rw [← h_r, ← h_q, hrq]; ring
    exact_mod_cast this
  subst hrr
  have e1 : intValue? (env "p" + 1) = some (i + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : intValue? (env "m" + -1 * 1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have e2' : intValue? (env "m" + -1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.body →
      w ≠ 0 ∧ 0 < env "c" * w ^ j ∧ (l < 1 → Real.log (env "c" * w ^ j) ≠ 0) ∧ (i < 0 → (env "a" * w ^ k + env "b" * Real.log (env "c" * w ^ j) ^ l) ≠ 0) := by
    intro w h
    simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkq, hkn, hkr, hm1, -Real.log_eq_zero] at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | tauto | (trace_state; sorry)
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i' hi' => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi'
    subst hi'
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, hkq, hkn, e2, e2', -Real.log_eq_zero, h1, h2]
    exact ⟨fun h => h3 (by omega), i, hkp, h4⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkq, hkn, e1, hm1, -Real.log_eq_zero, h1, h2]
    exact ⟨⟨⟨fun h => h3 (by omega), fun h => h4 (by omega)⟩, hW1'⟩, hW2'⟩
  · simp only [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨ht0, hc0, hL1, hS0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (k - 1) * (env "a" * t ^ k + env "b" * Real.log (env "c" * t ^ j) ^ l) ^ i) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, hkn, hkp, e2, e2']
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.body = (env "d" * t ^ k + env "e" * Real.log (env "c" * t ^ j) ^ (l - 1)) * (env "a" * t ^ k + env "b" * Real.log (env "c" * t ^ j) ^ l) ^ i * t⁻¹ := by
      simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkp, hkq, hkn, hkr, hm1]
      try ring
    set u1 := (env "b" * env "n" * env "q" * (env "p" + 1))⁻¹ with hu1_def
    set u2 := (env "b" * env "n" * env "q")⁻¹ with hu2_def
    have hU1 : (env "b" * env "n" * env "q" * (env "p" + 1)) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (env "b" * env "n" * env "q") * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.result) =
        fun w => env "e" * (env "a" * w ^ k + env "b" * Real.log (env "c" * w ^ j) ^ l) ^ (i + 1) * u1 + -1 * (env "a" * env "e" * env "m" + -1 * env "b" * env "d" * env "n" * env "q") * u2 * Φ "I1" w := by
      funext w
      simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkq, hkn, e1, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hLz : Real.log (env "c" * t ^ j) ≠ 0 ∨ 0 ≤ l := by
      by_cases h : l < 1
      · exact Or.inl (hL1 h)
      · exact Or.inr (by omega)
    have hSz : (env "a" * t ^ k + env "b" * Real.log (env "c" * t ^ j) ^ l) ≠ 0 ∨ 0 ≤ i + 1 := by
      by_cases h : i < 0
      · exact Or.inl (hS0 h)
      · exact Or.inr (by omega)
    have hlog : HasDerivAt (fun w => Real.log (env "c" * w ^ j)) ((j : ℝ) / t) t :=
      Toolkit.hasDerivAt_log_monomial _ t j hc0
    have hLq := (hasDerivAt_zpow l _ hLz).comp t hlog
    have hxk := hasDerivAt_zpow k t (Or.inl ht0)
    have hS := (hxk.const_mul (env "a")).add (hLq.const_mul (env "b"))
    have hSp := (hasDerivAt_zpow (i + 1) _ hSz).comp t hS
    refine (((hSp.const_mul (env "e")).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    generalize (env "a" * t ^ k + env "b" * Real.log (env "c" * t ^ j) ^ l) ^ i = Sp
    try rw [show t ^ k = t ^ (k - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ (Or.inl ht0), sub_add_cancel]]
    generalize t ^ (k - 1) = R
    generalize Real.log (env "c" * t ^ j) ^ (l - 1) = Lq1
    generalize (j : ℝ) / t = X at htX ⊢
    generalize t⁻¹ = ti at hti ⊢
    clear_value u1 u2
    simp only [h_m, h_p, h_q, h_n] at hU1 hU2 ⊢
    push_cast
    linear_combination Sp * ((env "e" * (env "a" * (k : ℝ) * R + env "b" * (l : ℝ) * Lq1 * X) * u2) * hU1 + (-(env "e" * (env "a" * (k : ℝ) * R + env "b" * (l : ℝ) * Lq1 * X) * ((i : ℝ) + 1) * u1) + env "e" * Lq1 * ti + env "d" * R) * hU2 + (-(env "d" * R) - env "e" * u2 * env "b" * (l : ℝ) * Lq1 * X) * hti + (env "e" * u2 * env "b" * (l : ℝ) * Lq1 * ti) * htX)

end

section
open OSR OSR.Calculus

/-- integration.rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase.conditions rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase.body rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase.result rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.conditions rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.body rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.result rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.integrals from rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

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
    first | exact ⟨h.1.2, h.2.1.2, h.2.2⟩ | (trace_state; sorry)
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hk_n, hk_q, hm1, -Real.log_eq_zero]
    first | exact ⟨⟨⟨fun _ => hw0 w h1, h1⟩, h2'⟩, hw0 w h1, h3⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_n, hk_q, hm1, hN0, -Real.log_eq_zero]
    first | exact ⟨⟨fun _ => hw0 w h1, h1⟩, ⟨⟨fun _ => hw0 w h1, h1⟩, h2'⟩, h3⟩ | (trace_state; sorry)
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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.5 #21: rewriting as another integral. -/
theorem rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.conditions
      rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.body rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.result
      rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, ⟨hbf, hbg⟩, hbh⟩, hbj⟩, hbk⟩ := hF
  obtain ⟨he1, hn1, hn2, ⟨⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩, ⟨hn7, hn8⟩, hn9⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_zero _ _ hbj.self_of_nhds
  have hbk0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbk.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbj.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd2.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp_div
    (f := fun v => I.ln (c * P.pow v n)) hbh.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).const_mul _).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbj0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbh0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbh0)).symm
  have hp3 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hbk hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (m + (-1)) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  generalize hz9 : a * W6 + b * W4 = z9 at *
  generalize hw1 : a * e * m + -(b * d * n * q) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz9
  grind

theorem rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate_holds_real : rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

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

/-- 3.5 #20: closed form. -/
theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.conditions
      rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.body rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, ⟨hbf, hbg⟩, hbh⟩, hbj⟩, hbk⟩ := hF
  obtain ⟨he1, hn1, he2, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_zero _ _ hbj.self_of_nhds
  have hbk0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbk.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbj.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp_div (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp_div
    (f := fun v => I.ln (c * P.pow v n)) hbh.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).const_mul _).mul_const _).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbj0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbh0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbh0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hbk hd1 hp1 hp2
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz9 : a * W5 + b * W4 = z9 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz9
  grind

theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_holds_real : rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.5 #20: closed form. -/
theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.conditions
      rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.body rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.result := by
  intro env hcs t hF
  simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase, rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, ⟨hbf, hbg⟩, hbh⟩, hbj⟩, hbk⟩ := hF
  obtain ⟨he1, hn1, he2, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, he3⟩ := hcs
  subst he1
  subst he3
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_zero _ _ hbj.self_of_nhds
  have hbk0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbk.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbj.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp_div (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp_div
    (f := fun v => I.ln (c * P.pow v n)) hbh.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).const_mul _).mul_const _).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbj0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbh0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbh0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hbk hd1 hp1 hp2
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz9 : a * W5 + b * W4 = z9 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz9
  grind

theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase_holds_real : rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase.HoldsForAllExponents .real :=
  rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerateZeroScaleCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.5 #21: rewriting as another integral. -/
theorem rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase.conditions
      rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase.body rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase.result
      rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase.integrals := by
  intro env hcs t hF
  simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase, rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "ConditionHoldsWithPowers" = ConditionHoldsWithPowers, env "Lp38Algebra" = Lp38Algebra, env "a" = a, env "b" = b, env
    "c" = c, env "d" = d, env "e" = e, env "env" = env, env "m" = m, env "n" = n, env "p" = p, env
    "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, ⟨hbe, ⟨hbf, hbg⟩, hbh⟩, hbj⟩, hbk⟩ := hF
  obtain ⟨he1, hn1, hn2, ⟨⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩, ⟨⟨hn7, hn8⟩, hn9⟩, -⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hbg0 := lc.ln_ne _ hbg.self_of_nhds
  have hbh0 := K.ne_zero _ _ hbh.self_of_nhds
  have hbj0 := K.ne_zero _ _ hbj.self_of_nhds
  have hbk0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbk.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * P.pow x m + b * P.pow (I.ln (c * P.pow x n)) q) (p + 1)
    :=
    hbj.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a * P.pow v m + b * P.pow (I.ln (c * P.pow v n)) q)
    hd2.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_add ((K.hasDerivAt_comp_div
    (f := fun v => I.ln (c * P.pow v n)) hbh.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _))).const_mul _))).const_mul _).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = P.pow
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p *
    (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbj0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.ln (c * P.pow t n)) (q + (-1)) = P.pow (I.ln (c * P.pow t n)) q /
    (I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbh0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbh0)).symm
  have hp3 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hbg hbh hbj hbk hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) (p + 1) = W1 at *
  generalize P.pow (a * P.pow t m + b * P.pow (I.ln (c * P.pow t n)) q) p = W2 at *
  generalize P.pow (I.ln (c * P.pow t n)) (q + (-1)) = W3 at *
  generalize P.pow (I.ln (c * P.pow t n)) q = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (m + (-1)) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  generalize hz9 : a * W6 + b * W4 = z9 at *
  generalize hw1 : a * e * m + -(b * d * n * q) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz9
  grind

theorem rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase_holds_real : rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase.HoldsForAllExponents .real :=
  rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerateConstantLogCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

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

section

open OSR OSR.Calculus Filter Topology

/-- RUBI 3.5 #27 over ℂ: with a = q = 3, r = 2 and the other parameters 1 the result jumps
at x = -1, on the branch cut of the logarithm. -/
theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm_not_holds_complex_integer_exponents : ¬ rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm.Holds .complex := by
  intro rule
  let env : String → ℂ := fun s => if s = "q" ∨ s = "a" then 3 else if s = "r" then 2 else 1
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1 : ℂ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℂ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have src : ∀ᶠ w in 𝓝 (-1 : ℂ), Defined FieldInterpretation.complex (Function.update env "x" w)
      rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm.body := by
    filter_upwards [isOpen_ne.mem_nhds (show (-1 : ℂ) ≠ 0 by norm_num)] with w hw
    norm_num [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm, Defined, eval, FieldInterpretation.complex, env, im, i1, i2, i3, hw]
  have hc := (rule env (by
    norm_num [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, env]) (-1)
      src).2.continuousAt
  let P : ℂ × ℂ → ℂ := fun z => (3 * z.1 + z.2 ^ 3) ^ 2 * 6⁻¹
  have hP : ContinuousAt (fun z => P (z, Complex.log z)) (-1) := by
    convert hc using 1
    funext z
    norm_num [P, rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm, eval, FieldInterpretation.complex, env, im, i1, i2, i3]
  have h := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hP
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : (Real.pi : ℂ) ^ 3 * Complex.I = 0 := by
    have hI : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have e1 : ((Real.pi : ℂ) * Complex.I) ^ 3 = -(Real.pi : ℂ) ^ 3 * Complex.I := by
      rw [mul_pow, hI]; ring
    have e2 : (-((Real.pi : ℂ) * Complex.I)) ^ 3 = (Real.pi : ℂ) ^ 3 * Complex.I := by
      rw [show (-((Real.pi : ℂ) * Complex.I)) ^ 3 = -((Real.pi : ℂ) * Complex.I) ^ 3 by ring, e1]
      ring
    simp only [P, e1, e2] at h
    linear_combination (1 / 2 : ℂ) * h
  exact (mul_ne_zero (pow_ne_zero 3 hpi) Complex.I_ne_zero) h2

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm_holds_real : rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm, rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h5 := h (.ne (.var "q") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm_holds_real_integer_exponents : rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "q")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm, rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h5 := h (.ne (.var "q") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.conditions rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.body rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.result rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "m" = m, env "b" = b, env "r" = r, env "c" = c,
      env "n" = n, env "q" = q, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, ⟨H12, H13⟩, H14⟩, H15⟩ := hF
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) * r) (r := P.pow x r ^ k1) k1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * r) (r := P.pow x m * (P.pow x r)⁻¹) 1 (-1) 0 H10 H11
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow (I.ln (c * P.pow x n)) q * P.pow x r * b + P.pow x m
      * a ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a * P.pow x m + b * P.pow x r * P.pow (I.ln (c
      * P.pow x n)) q) (e := (k1 : 𝕜)) (r := (P.pow (I.ln (c * P.pow x n)) q * P.pow x r
      * b + P.pow x m * a) ^ k1) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (by
      rw [show a * P.pow x m + b * P.pow x r * P.pow (I.ln (c * P.pow x n)) q = (P.pow (I.ln (c
          * P.pow x n)) q * P.pow x r * b + P.pow x m * a) by ring, ])
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H11)
  have hn2 : a * (P.pow x m * (P.pow x r)⁻¹) + b * P.pow (I.ln (c * P.pow x n)) q ≠ 0 := by
    rw [show a * (P.pow x m * (P.pow x r)⁻¹) + b * P.pow (I.ln (c
        * P.pow x n)) q = ((P.pow (I.ln (c * P.pow x n)) q * P.pow x r * b + P.pow x m
        * a)) / (P.pow x r) by (generalize P.pow (I.ln (c * P.pow x n)) q = X6 at *; generalize P.pow x r = X2 at *; generalize P.pow x m = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) ((L.pow_ne H11))
  have hz1 : P.pow x r ^ (-k1) = (P.pow x r ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H11) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a * (P.pow x m * (P.pow x r)⁻¹) + b * P.pow (I.ln (c
      * P.pow x n)) q) (e := (k1 : 𝕜)) (r := (P.pow (I.ln (c * P.pow x n)) q * P.pow x r
      * b + P.pow x m * a) ^ k1 * (P.pow x r ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a * (P.pow x m * (P.pow x r)⁻¹) + b * P.pow (I.ln (c
          * P.pow x n)) q = (P.pow (I.ln (c * P.pow x n)) q * P.pow x r * b + P.pow x m * a)
          * P.pow x r ^ (-1 : ℤ) by (generalize P.pow (I.ln (c * P.pow x n)) q = X6 at *; generalize P.pow x r = X2 at *; generalize P.pow x m = X1 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x r), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨hp1.1, ⟨hp2.1, ⟨H12, H13⟩, H14⟩, hp4.1⟩, ?_⟩
  have hx2 : P.pow x r ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H11))
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize P.pow x n = X3 at *
  generalize X2 ^ k1 = X4 at *
  generalize I.ln (c * X3) = X5 at *
  generalize P.pow X5 q = X6 at *
  generalize (P.pow (I.ln (c * X3)) q * X2 * b + X1 * a) ^ k1 = X7 at *
  field_simp

theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_real : rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.HoldsForAllExponents .real := rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_complex : rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.HoldsForAllExponents .complex := rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
