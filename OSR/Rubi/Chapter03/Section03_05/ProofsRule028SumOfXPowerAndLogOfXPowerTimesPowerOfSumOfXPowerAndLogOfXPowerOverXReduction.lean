module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MonomialDerivatives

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

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_add_one _root_.OSR.Toolkit.intValue_complex_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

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
    refine ⟨?_, ?_, ?_, ?_⟩ <;> tauto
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

end

end OSR.Rubi
