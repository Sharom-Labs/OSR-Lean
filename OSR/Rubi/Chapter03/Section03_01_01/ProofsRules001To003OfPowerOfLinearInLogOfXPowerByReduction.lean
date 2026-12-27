module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_01.StatedRules001To006
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.SampleValues
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology

/-- The integrand of `rubi03_01_01Rule001LogOfXPowerClosedForm` is defined exactly where `c x^k > 0`, `k`
the integer value of `n`, and `x ≠ 0` if `k < 0`. -/
theorem Section03_01_01.log_monomial_defined (env : String → ℝ) {k : ℤ}
    (hk : intValue? (env "n") = some k) (w : ℝ) :
    Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_01Rule001LogOfXPowerClosedForm.body ↔
      (k < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ k := by
  simp [rubi03_01_01Rule001LogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real, string_c_ne_x, string_n_ne_x, hk]

theorem rubi03_01_01Rule001LogOfXPowerClosedForm_holds_real_integer_exponents : rubi03_01_01Rule001LogOfXPowerClosedForm.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" [] rubi03_01_01Rule001LogOfXPowerClosedForm.body rubi03_01_01Rule001LogOfXPowerClosedForm.result
  rw [antiderivativeHoldsUnderConditions_nil]
  intro env t hF
  obtain ⟨k, hk⟩ : ∃ k, intValue? (env "n") = some k := by
    have h := hF.self_of_nhds
    simp only [rubi03_01_01Rule001LogOfXPowerClosedForm, Defined, eval, FieldInterpretation.real] at h
    obtain ⟨⟨-, -, -, k, hk, -⟩, -⟩ := h
    simp only [Function.update_apply, string_n_ne_x, ite_false] at hk
    exact ⟨k, hk⟩
  have hn : env "n" = k := (intValue?_eq_some_iff _ _).1 hk
  have hD := Section03_01_01.log_monomial_defined env hk
  have hDG : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_01Rule001LogOfXPowerClosedForm.result ↔
      (k < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ k := by
    intro w
    rw [← hD w]
    simp [rubi03_01_01Rule001LogOfXPowerClosedForm, Defined]
  have hE : ∀ w, eval FieldInterpretation.real (Function.update env "x" w) rubi03_01_01Rule001LogOfXPowerClosedForm.result =
      w * Real.log (env "c" * w ^ k) + -1 * env "n" * w := by
    intro w
    simp [rubi03_01_01Rule001LogOfXPowerClosedForm, eval, FieldInterpretation.real, string_c_ne_x, string_n_ne_x, hk]
  have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_01Rule001LogOfXPowerClosedForm.body =
      Real.log (env "c" * t ^ k) := by
    simp [rubi03_01_01Rule001LogOfXPowerClosedForm, eval, FieldInterpretation.real, string_c_ne_x, string_n_ne_x, hk]
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact (hDG w).2 ((hD w).1 hw)
  · obtain ⟨hk0, hpos⟩ := (hD t).1 hF.self_of_nhds
    have hne : t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi03_01_01Rule001LogOfXPowerClosedForm.result) =
        fun w => w * Real.log (env "c" * w ^ k) + -1 * env "n" * w := funext hE
    rw [hEF, hfun]
    have hlog := ((hasDerivAt_zpow k t hne).const_mul (env "c")).log hpos.ne'
    have h := ((hasDerivAt_id' t).mul hlog).add ((hasDerivAt_id' t).const_mul (-1 * env "n"))
    refine h.congr_deriv ?_
    rw [hn]
    rcases eq_or_ne k 0 with rfl | hk1
    · simp
    · have ht : t ≠ 0 := by
        rcases hne with h | h
        · exact h
        · intro h0
          subst h0
          rw [zero_zpow k hk1, mul_zero] at hpos
          exact lt_irrefl 0 hpos
      have hc : env "c" ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      rw [zpow_sub_one₀ ht]
      field_simp
      ring

/-- **Counterexample** to `∫ log(c xⁿ) = x log(c xⁿ) - n x` over ℂ, at
`c = n = 1` and `x = -1`. -/
theorem rubi03_01_01Rule001LogOfXPowerClosedForm_not_holds_complex_integer_exponents : ¬ rubi03_01_01Rule001LogOfXPowerClosedForm.Holds .complex := by
  show ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" [] rubi03_01_01Rule001LogOfXPowerClosedForm.body rubi03_01_01Rule001LogOfXPowerClosedForm.result
  rw [antiderivativeHoldsUnderConditions_nil]
  intro h
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), Defined FieldInterpretation.complex
      (Function.update (fun s => if s = "c" ∨ s = "n" then 1 else 0) "x" v) rubi03_01_01Rule001LogOfXPowerClosedForm.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi03_01_01Rule001LogOfXPowerClosedForm, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_one, hv]
  have hc := (h _ (-1) hF).2.continuousAt
  apply not_continuousAt_comp_log_of_jump (fun w l => w * l - w) (by fun_prop) (by
    intro h; have := congrArg Complex.im h; simp at this; linarith [Real.pi_pos])
  convert hc using 1
  funext w
  simp [rubi03_01_01Rule001LogOfXPowerClosedForm, eval, FieldInterpretation.complex, Toolkit.intValue_one]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction with NeQ[Multiply[b, n, Add[p, 1]], 0] (numerically checked) -/
def rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9057
  description := "rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReduction with NeQ[Multiply[b, n, Add[p, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:3" "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#3"

end

section
open OSR OSR.Calculus Filter Topology

/-- Integration by parts reduces `(a + b log(c x^n))^p` over ℝ, for every
integer `p > 0` (the fragment interprets `arith1#power` for integer exponents
only). -/
theorem rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction_holds_real_integer_exponents : rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.conditions rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.body rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.result
    rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.integrals
  intro env hc t hF
  have hp0 : 0 < env "p" := by
    have h := hc (.gt (Toolkit.variableExpression "p") (.int 0)) (by simp [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hk : intValue? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hk] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn] at h
  have hpk : env "p" = p := (intValue?_eq_some_iff _ _).1 hk
  have hnk : env "n" = n := (intValue?_eq_some_iff _ _).1 hkn
  have hp1 : 1 ≤ p := by
    have : (0 : ℝ) < p := hpk ▸ hp0
    exact_mod_cast this
  have hkm : intValue? (env "p" + -1) = some (p - 1) := by
    rw [intValue?_eq_some_iff, hpk]; push_cast; ring
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.body ↔
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n := by
    intro w
    have : ¬ p < 0 := by omega
    simp [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hk, hkn, this]
  have hpos := ((hD t).1 hF.self_of_nhds).2
  have hn0 := ((hD t).1 hF.self_of_nhds).1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := (hD w).1 hw
    have : ¬ p - 1 < 0 := by omega
    simp [Defined, eval, FieldInterpretation.real, hkn, hkm, this]
    exact h
  · filter_upwards [hF] with w hw
    have h := (hD w).1 hw
    have : ¬ p < 0 := by omega
    simp [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk, hkn, this]
    exact h
  · simp only [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hne : t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (hn0 h)
      · exact Or.inr (by omega)
    have hA := ((((hasDerivAt_zpow n t hne).const_mul (env "c")).log hpos.ne').const_mul
      (env "b")).const_add (env "a")
    have hAp := (hasDerivAt_zpow p _ (Or.inr (by omega))).comp t hA
    have h := ((hasDerivAt_id' t).mul hAp).add (hΦ.const_mul (-1 * env "b" * env "n" * env "p"))
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" w)
        rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.result) = fun w =>
          w * ((fun y => y ^ p) ∘ fun w => env "a" + env "b" * Real.log (env "c" * w ^ n)) w +
            -1 * env "b" * env "n" * env "p" * Φ "I1" w := by
      funext w
      simp [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk, hkn]
    have hval : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.body =
        (env "a" + env "b" * Real.log (env "c" * t ^ n)) ^ p := by
      simp [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, eval, FieldInterpretation.real, hk, hkn]
    rw [hfun, hval]
    refine h.congr_deriv ?_
    simp only [Function.comp, eval, FieldInterpretation.real, Function.update_self, Function.update_apply]
    simp [hkn, hkm]
    rw [hnk, hpk]
    rcases eq_or_ne n 0 with rfl | hn1
    · simp
    · have ht : t ≠ 0 := by
        rcases hne with h | h
        · exact h
        · intro h0
          subst h0
          rw [zero_zpow n hn1, mul_zero] at hpos
          exact lt_irrefl 0 hpos
      have hc : env "c" ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      have hz : t ^ n ≠ 0 := zpow_ne_zero n ht
      rw [zpow_sub_one₀ ht]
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

/-- complex: counterexample at the branch cut of the principal logarithm: at a = 0, b = c = n = p = 1 the integrand log x is defined near x = -1, but the result x log x - Φ(x) jumps across the cut for every continuous Φ (Lean theorem logLinPow_counterexample_complex). -/
theorem rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction_not_holds_complex_integer_exponents : ¬ rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.conditions rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.body rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.result
    rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.integrals
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.integrals.lookup h).map
        (eval FieldInterpretation.complex (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "n" ∨ s = "p" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine Toolkit.not_reductionHolds_of_result_not_continuousAt (fun s => if s = "b" ∨ s = "c" ∨ s = "n" ∨ s = "p" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, hv]
  · simp only [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [hΦd, List.lookup]; exact hasDerivAt_mul_const _)
  · have hfun : (fun v => eval FieldInterpretation.complex (assignmentWithIntegralValues (fun s => if s = "b" ∨ s = "c" ∨ s = "n" ∨ s = "p" then 1 else 0 : String → ℂ)
        (rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" v) rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.result) = fun w => (fun w l => w * l) w (Complex.log w) + (fun w => -Φ "I1" w) w := by
      funext w
      simp [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Toolkit.intValue_complex_two_add_neg_one]
      try ring
    rw [hfun]
    exact Toolkit.not_continuousAt_comp_log_add_of_jump (fun w l => w * l) (by fun_prop) (by intro h; have := congrArg Complex.im h; simp at this; linarith [Real.pi_pos])
      (fun w => -Φ "I1" w) (by simp only [hΦd]; fun_prop)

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.1 #3** with `b n (p + 1) ≠ 0`, over ℝ: `x (n/x) = n` makes the reduction of
`(a + b log (c xⁿ))^p` exact. -/
theorem rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate.conditions rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate.body
    rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate.result rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW : env "b" * env "n" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn] at h
  have hp : env "p" = (q : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hkp1 : intValue? (env "p" + 1) = some (q + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate.body →
      (j < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ j ∧
        (q < 0 → env "a" + env "b" * Real.log (env "c" * w ^ j) ≠ 0) := by
    intro w h
    simp [rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkn, hkp1]
    exact ⟨⟨h1, h2⟩, fun h => h3 (by omega)⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    simp [rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hkp1, hm1]
    first | exact ⟨⟨⟨h1, h2⟩, fun h => h3 (by omega)⟩, hW'⟩ | exact ⟨⟨⟨h1, h2⟩, fun h => h3 (by omega)⟩, fun _ => hW'⟩
  · simp only [rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨-, hc0, hL⟩ := ht
    have hL0 : env "a" + env "b" * Real.log (env "c" * t ^ j) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (hL (by omega))
      · exact Or.inr (by omega)
    have hLq : env "a" + env "b" * Real.log (env "c" * t ^ j) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (hL h)
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, hkp1]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate.body =
        (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ q := by
      simp [rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, hkp, hkn]
    set u := (env "b" * env "n" * (env "p" + 1))⁻¹ with hu_def
    have hU : env "b" * env "n" * (env "p" + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate.result) =
        fun w => w * (env "a" + env "b" * Real.log (env "c" * w ^ j)) ^ (q + 1) * u + -1 * u * Φ "I1" w := by
      funext w
      simp [rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hkp1, hu_def, hm1]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hd1 : HasDerivAt (fun w => env "a" + env "b" * Real.log (env "c" * w ^ j)) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hP := (hasDerivAt_zpow (q + 1) _ hL0).comp t hd1
    refine ((((hasDerivAt_id' t).mul hP).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ j)) ^ q = Y
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u
    simp only [hp, hn] at hU ⊢
    push_cast
    linear_combination Y * hU + (u * ((q : ℝ) + 1) * Y * env "b") * htX

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.1 #3: raising `p` by 1. -/
theorem rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate.body rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate.result
      rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hi1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.ln (c * P.pow v n)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * ln1 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/
