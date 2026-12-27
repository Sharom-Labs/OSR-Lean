module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules001To051
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MonomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- complex: counterexample at the branch cut of the principal logarithm: at a = e = 0 and b = c = n = p = d = f = r = q = 1 the integrand log x is defined near x = -1, but the result x log x - Φ(x) jumps across the cut (Lean theorem logPowLogPow_counterexample_complex). -/
theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction_not_holds_complex_integer_exponents : ¬ rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.conditions rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.body rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.result
    rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.integrals
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.integrals.lookup h).map
        (eval FieldInterpretation.complex (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "n" ∨ s = "p" ∨ s = "d" ∨ s = "f" ∨ s = "r" ∨ s = "q" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine Toolkit.not_reductionHolds_of_result_not_continuousAt (fun s => if s = "b" ∨ s = "c" ∨ s = "n" ∨ s = "p" ∨ s = "d" ∨ s = "f" ∨ s = "r" ∨ s = "q" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, hv]
  · simp only [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [hΦd, List.lookup]; exact hasDerivAt_mul_const _)
  · have hfun : (fun v => eval FieldInterpretation.complex (assignmentWithIntegralValues (fun s => if s = "b" ∨ s = "c" ∨ s = "n" ∨ s = "p" ∨ s = "d" ∨ s = "f" ∨ s = "r" ∨ s = "q" then 1 else 0 : String → ℂ)
        (rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" v) rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.result) = fun w => (fun w l => w * l) w (Complex.log w) + (fun w => -Φ "I2" w) w := by
      funext w
      simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Toolkit.intValue_complex_two_add_neg_one]
      try ring
    rw [hfun]
    exact Toolkit.not_continuousAt_comp_log_add_of_jump (fun w l => w * l) (by fun_prop) (by intro h; have := congrArg Complex.im h; simp at this; linarith [Real.pi_pos])
      (fun w => -Φ "I2" w) (by simp only [hΦd]; fun_prop)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- Integration by parts for a product of two powers of logarithms, over ℝ. -/
theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction_holds_real_integer_exponents : rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.conditions rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.body
    rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.result rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.integrals
  intro env hc t hF
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction])
  have hgq := hc (.gt (.var "q") (.int 0)) (by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction])
  have hip := hc (.int (.var "p")) (by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction])
  have hiq := hc (.int (.var "q")) (by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction])
  obtain ⟨-, p, hkp⟩ := hip
  obtain ⟨-, q, hkq⟩ := hiq
  simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgp hgq hkp hkq
  have hp : 0 < p := by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp] at hgp; exact_mod_cast hgp
  have hq : 0 < q := by rw [Toolkit.eq_intCast_of_intValue_eq_some hkq] at hgq; exact_mod_cast hgq
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkr] at h
  have hp1 : intValue? (env "p" + -1) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [Toolkit.eq_intCast_of_intValue_eq_some hkp]; push_cast; ring)
  have hq1 : intValue? (env "q" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [Toolkit.eq_intCast_of_intValue_eq_some hkq]; push_cast; ring)
  have hp1n : ¬ p - 1 < 0 := by omega
  have hq1n : ¬ q - 1 < 0 := by omega
  have hpn : ¬ p < 0 := by omega
  have hqn : ¬ q < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction.body →
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n ∧ (r < 0 → w ≠ 0) ∧ 0 < env "f" * w ^ r := by
    intro w h
    simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn, hkr, hkp, hkq, hpn, hqn] at h
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨h1, h2, h3, h4⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkn, hkr, hkp, hkq, hp1, hq1, hpn, hqn, hp1n, hq1n]
      exact ⟨⟨h1, h2⟩, h3, h4⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hkr, hkp, hkq, hpn, hqn]
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  · simp only [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨-, hc0, -, hf0⟩ := hD t hF.self_of_nhds
    set L1 : ℝ → ℝ := fun w => env "a" + env "b" * Real.log (env "c" * w ^ n) with hL1
    set L2 : ℝ → ℝ := fun w => env "d" + env "e" * Real.log (env "f" * w ^ r) with hL2
    have hd1 : HasDerivAt L1 (env "b" * ((n : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t n hc0).const_mul _).const_add _
    have hd2 : HasDerivAt L2 (env "e" * ((r : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t r hf0).const_mul _).const_add _
    have hP : HasDerivAt (fun w => L1 w ^ p) ((p : ℝ) * L1 t ^ (p - 1) * (env "b" * ((n : ℝ) / t))) t :=
      (hasDerivAt_zpow p (L1 t) (Or.inr hp.le)).comp t hd1
    have hQ : HasDerivAt (fun w => L2 w ^ q) ((q : ℝ) * L2 t ^ (q - 1) * (env "e" * ((r : ℝ) / t))) t :=
      (hasDerivAt_zpow q (L2 t) (Or.inr hq.le)).comp t hd2
    have key := ((((hasDerivAt_id t).mul hP).mul hQ).add (hΦ1.const_mul
      (-1 * env "e" * env "q" * env "r"))).add (hΦ2.const_mul (-1 * env "b" * env "n" * env "p"))
    convert key using 1
    · funext w
      simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkn, hkr, hkp, hkq, hL1, hL2]
    · simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, eval, FieldInterpretation.real, hkn, hkr, hkp, hkq, hp1, hq1, hL1, hL2]
      have e1 := Toolkit.mul_intCast_div_self_of_monomial_pos _ t n hc0
      have e2 := Toolkit.mul_intCast_div_self_of_monomial_pos _ t r hf0
      rw [Toolkit.eq_intCast_of_intValue_eq_some hkn, Toolkit.eq_intCast_of_intValue_eq_some hkr, Toolkit.eq_intCast_of_intValue_eq_some hkp, Toolkit.eq_intCast_of_intValue_eq_some hkq]
      generalize env "a" + env "b" * Real.log (env "c" * t ^ n) = A
      generalize env "d" + env "e" * Real.log (env "f" * t ^ r) = B
      linear_combination (-(p : ℝ) * env "b" * A ^ (p - 1) * B ^ q) * e1 +
        (-(q : ℝ) * env "e" * A ^ p * B ^ (q - 1)) * e2

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.5 #23: rewriting as the same integral. -/
theorem rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated.conditions
      rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated.body rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated.result
      rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_real : rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_complex : rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_01_05Rule032TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 3.1.5 #25: rewriting as the same integral. -/
theorem rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated.conditions
      rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated.body rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated.result
      rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_real : rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_complex : rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_01_05Rule035TwoPowersOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
