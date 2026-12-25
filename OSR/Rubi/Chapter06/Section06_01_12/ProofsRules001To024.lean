module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules001To074
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.LinearCombinationOfIntegrals
import OSR.Rubi.Stated.Common
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_neg_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_add_two
open OSR OSR.Calculus Filter Topology

theorem rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution_holds_real_integer_exponents : rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.Holds .real := by
  apply Toolkit.substitutionHolds_oneOverX rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.body (rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.integrals[0]!).2
  intro env guards w hw
  have gn := guards _ (show rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.conditions[0]! ∈ rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.conditions by simp [rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have gnegative := guards _ (show rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.conditions[1]! ∈ rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.conditions by simp [rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, FieldInterpretation.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gp := guards _ (show rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.conditions[2]! ∈ rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution.conditions by simp [rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  simp [rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution, Defined, eval, FieldInterpretation.real, en, ep, hn] at hw ⊢
  tauto

theorem rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution_holds_real_integer_exponents : rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.Holds .real := by
  apply Toolkit.substitutionHolds_oneOverX rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.body (rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.integrals[0]!).2
  intro env guards w hw
  have gn := guards _ (show rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.conditions[0]! ∈ rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.conditions by simp [rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution])
  obtain ⟨kn, hkn⟩ := gn.2
  have en : env "n" = (kn:ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have gnegative := guards _ (show rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.conditions[1]! ∈ rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.conditions by simp [rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution])
  have hn : kn < 0 := by
    have h : env "n" < 0 := by simpa [eval, FieldInterpretation.real] using gnegative.2.2
    rw [en] at h
    exact_mod_cast h
  have gp := guards _ (show rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.conditions[2]! ∈ rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution.conditions by simp [rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution])
  obtain ⟨kp, hkp⟩ := gp.2
  have ep : env "p" = (kp:ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  simp [rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution, Defined, eval, FieldInterpretation.real, en, ep, hn] at hw ⊢
  tauto

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_01_12Rule021SinhOfBinomialOverXExpansion_holds_real_integer_exponents : rubi06_01_12Rule021SinhOfBinomialOverXExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule021SinhOfBinomialOverXExpansion.conditions rubi06_01_12Rule021SinhOfBinomialOverXExpansion.body rubi06_01_12Rule021SinhOfBinomialOverXExpansion.result rubi06_01_12Rule021SinhOfBinomialOverXExpansion.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | k_n
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_12Rule021SinhOfBinomialOverXExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule021SinhOfBinomialOverXExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rubi06_01_12Rule021SinhOfBinomialOverXExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto | (trace_state; sorry))
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule021SinhOfBinomialOverXExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
  · simp only [rubi06_01_12Rule021SinhOfBinomialOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rubi06_01_12Rule021SinhOfBinomialOverXExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hb
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_12Rule021SinhOfBinomialOverXExpansion.integrals.map (·.1)) Φ "x" w) rubi06_01_12Rule021SinhOfBinomialOverXExpansion.result) =
        fun w => eval FieldInterpretation.real env (.app1 .sinh (.var "c")) * Φ "I1" w + eval FieldInterpretation.real env (.app1 .cosh (.var "c")) * Φ "I2" w := by
      funext w; simp [rubi06_01_12Rule021SinhOfBinomialOverXExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi06_01_12Rule021SinhOfBinomialOverXExpansion, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    simp only [Real.sinh_add, Real.cosh_add]
    ring

theorem rubi06_01_12Rule022CoshOfBinomialOverXExpansion_holds_real_integer_exponents : rubi06_01_12Rule022CoshOfBinomialOverXExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule022CoshOfBinomialOverXExpansion.conditions rubi06_01_12Rule022CoshOfBinomialOverXExpansion.body rubi06_01_12Rule022CoshOfBinomialOverXExpansion.result rubi06_01_12Rule022CoshOfBinomialOverXExpansion.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | k_n
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_12Rule022CoshOfBinomialOverXExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule022CoshOfBinomialOverXExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rubi06_01_12Rule022CoshOfBinomialOverXExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto | (trace_state; sorry))
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule022CoshOfBinomialOverXExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
  · simp only [rubi06_01_12Rule022CoshOfBinomialOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rubi06_01_12Rule022CoshOfBinomialOverXExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hb
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_12Rule022CoshOfBinomialOverXExpansion.integrals.map (·.1)) Φ "x" w) rubi06_01_12Rule022CoshOfBinomialOverXExpansion.result) =
        fun w => eval FieldInterpretation.real env (.app1 .cosh (.var "c")) * Φ "I1" w + eval FieldInterpretation.real env (.app1 .sinh (.var "c")) * Φ "I2" w := by
      funext w; simp [rubi06_01_12Rule022CoshOfBinomialOverXExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi06_01_12Rule022CoshOfBinomialOverXExpansion, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    simp only [Real.sinh_add, Real.cosh_add]
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_01_12Rule001SinhOfBinomialExpansion_holds_real_integer_exponents : rubi06_01_12Rule001SinhOfBinomialExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule001SinhOfBinomialExpansion.conditions rubi06_01_12Rule001SinhOfBinomialExpansion.body rubi06_01_12Rule001SinhOfBinomialExpansion.result rubi06_01_12Rule001SinhOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule001SinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule001SinhOfBinomialExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule001SinhOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_01_12Rule001SinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule001SinhOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_01_12Rule001SinhOfBinomialExpansion_holds_complex_integer_exponents : rubi06_01_12Rule001SinhOfBinomialExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_12Rule001SinhOfBinomialExpansion.conditions rubi06_01_12Rule001SinhOfBinomialExpansion.body rubi06_01_12Rule001SinhOfBinomialExpansion.result rubi06_01_12Rule001SinhOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule001SinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule001SinhOfBinomialExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule001SinhOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_01_12Rule001SinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule001SinhOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_01_12Rule002CoshOfBinomialExpansion_holds_real_integer_exponents : rubi06_01_12Rule002CoshOfBinomialExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule002CoshOfBinomialExpansion.conditions rubi06_01_12Rule002CoshOfBinomialExpansion.body rubi06_01_12Rule002CoshOfBinomialExpansion.result rubi06_01_12Rule002CoshOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule002CoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule002CoshOfBinomialExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule002CoshOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_01_12Rule002CoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule002CoshOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_01_12Rule002CoshOfBinomialExpansion_holds_complex_integer_exponents : rubi06_01_12Rule002CoshOfBinomialExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_12Rule002CoshOfBinomialExpansion.conditions rubi06_01_12Rule002CoshOfBinomialExpansion.body rubi06_01_12Rule002CoshOfBinomialExpansion.result rubi06_01_12Rule002CoshOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule002CoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule002CoshOfBinomialExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule002CoshOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_01_12Rule002CoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule002CoshOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_01_12Rule009SinhOfBinomialExpansion_holds_real_integer_exponents : rubi06_01_12Rule009SinhOfBinomialExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule009SinhOfBinomialExpansion.conditions rubi06_01_12Rule009SinhOfBinomialExpansion.body rubi06_01_12Rule009SinhOfBinomialExpansion.result rubi06_01_12Rule009SinhOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule009SinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule009SinhOfBinomialExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule009SinhOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_01_12Rule009SinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule009SinhOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_01_12Rule009SinhOfBinomialExpansion_holds_complex_integer_exponents : rubi06_01_12Rule009SinhOfBinomialExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_12Rule009SinhOfBinomialExpansion.conditions rubi06_01_12Rule009SinhOfBinomialExpansion.body rubi06_01_12Rule009SinhOfBinomialExpansion.result rubi06_01_12Rule009SinhOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule009SinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule009SinhOfBinomialExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule009SinhOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_01_12Rule009SinhOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule009SinhOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_01_12Rule010CoshOfBinomialExpansion_holds_real_integer_exponents : rubi06_01_12Rule010CoshOfBinomialExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule010CoshOfBinomialExpansion.conditions rubi06_01_12Rule010CoshOfBinomialExpansion.body rubi06_01_12Rule010CoshOfBinomialExpansion.result rubi06_01_12Rule010CoshOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule010CoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule010CoshOfBinomialExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule010CoshOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi06_01_12Rule010CoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule010CoshOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Real.sinh_eq, Real.cosh_eq]
    first | ring_nf | (trace_state; sorry)

theorem rubi06_01_12Rule010CoshOfBinomialExpansion_holds_complex_integer_exponents : rubi06_01_12Rule010CoshOfBinomialExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_12Rule010CoshOfBinomialExpansion.conditions rubi06_01_12Rule010CoshOfBinomialExpansion.body rubi06_01_12Rule010CoshOfBinomialExpansion.result rubi06_01_12Rule010CoshOfBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule010CoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_01_12Rule010CoshOfBinomialExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi06_01_12Rule010CoshOfBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
  · simp only [rubi06_01_12Rule010CoshOfBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi06_01_12Rule010CoshOfBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)) ?_
    simp only [Complex.sinh, Complex.cosh]
    first | ring_nf | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi06_01_12Rule021SinhOfBinomialOverXExpansion_holds_complex_integer_exponents : rubi06_01_12Rule021SinhOfBinomialOverXExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_12Rule021SinhOfBinomialOverXExpansion.conditions
    rubi06_01_12Rule021SinhOfBinomialOverXExpansion.body rubi06_01_12Rule021SinhOfBinomialOverXExpansion.result rubi06_01_12Rule021SinhOfBinomialOverXExpansion.integrals
  refine two_integral_expansion_holds_with_definedness (I := FieldInterpretation.complex) _
    ((rubi06_01_12Rule021SinhOfBinomialOverXExpansion.integrals[0]!).2) ((rubi06_01_12Rule021SinhOfBinomialOverXExpansion.integrals[1]!).2)
    (.app1 .sinh (.var "c")) (.app1 .cosh (.var "c")) (by decide) (by decide) ?_
  intro env _ t hF
  refine ⟨by simp [Defined, FieldInterpretation.complex], by simp [Defined, FieldInterpretation.complex], ?_, ?_, ?_⟩
  · filter_upwards [hF] with w hw
    simpa [rubi06_01_12Rule021SinhOfBinomialOverXExpansion, Defined, FieldInterpretation.complex] using hw
  · filter_upwards [hF] with w hw
    simpa [rubi06_01_12Rule021SinhOfBinomialOverXExpansion, Defined, FieldInterpretation.complex] using hw
  · simp [rubi06_01_12Rule021SinhOfBinomialOverXExpansion, eval, FieldInterpretation.complex, Complex.sinh_add]
    ring

theorem rubi06_01_12Rule022CoshOfBinomialOverXExpansion_holds_complex_integer_exponents : rubi06_01_12Rule022CoshOfBinomialOverXExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_12Rule022CoshOfBinomialOverXExpansion.conditions
    rubi06_01_12Rule022CoshOfBinomialOverXExpansion.body rubi06_01_12Rule022CoshOfBinomialOverXExpansion.result rubi06_01_12Rule022CoshOfBinomialOverXExpansion.integrals
  refine two_integral_expansion_holds_with_definedness (I := FieldInterpretation.complex) _
    ((rubi06_01_12Rule022CoshOfBinomialOverXExpansion.integrals[0]!).2) ((rubi06_01_12Rule022CoshOfBinomialOverXExpansion.integrals[1]!).2)
    (.app1 .cosh (.var "c")) (.app1 .sinh (.var "c")) (by decide) (by decide) ?_
  intro env _ t hF
  refine ⟨by simp [Defined, FieldInterpretation.complex], by simp [Defined, FieldInterpretation.complex], ?_, ?_, ?_⟩
  · filter_upwards [hF] with w hw
    simpa [rubi06_01_12Rule022CoshOfBinomialOverXExpansion, Defined, FieldInterpretation.complex] using hw
  · filter_upwards [hF] with w hw
    simpa [rubi06_01_12Rule022CoshOfBinomialOverXExpansion, Defined, FieldInterpretation.complex] using hw
  · simp [rubi06_01_12Rule022CoshOfBinomialOverXExpansion, eval, FieldInterpretation.complex, Complex.cosh_add]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.1.12 #19: splitting into two integrals. -/
theorem rubi06_01_12Rule021SinhOfBinomialOverXExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule021SinhOfBinomialOverXExpansion.conditions
      rubi06_01_12Rule021SinhOfBinomialOverXExpansion.body rubi06_01_12Rule021SinhOfBinomialOverXExpansion.result
      rubi06_01_12Rule021SinhOfBinomialOverXExpansion.integrals := by
  intro env _ t hF
  simp [rubi06_01_12Rule021SinhOfBinomialOverXExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hdh2 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hdh3 : I.fnDefined UnaryOperation.cosh c := fc.cosh_def _
  have hdh4 : I.fnDefined UnaryOperation.sinh c := fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.sinh_add_and_cosh_add (c + d * P.pow t n) c (d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  have hsc2 := fc.hsq (d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (d * P.pow t n) = sh2 at *
  generalize I.fn UnaryOperation.cosh (d * P.pow t n) = ch2 at *
  have hsc4 := fc.hsq c
  generalize I.fn UnaryOperation.sinh c = sh3 at *
  generalize I.fn UnaryOperation.cosh c = ch3 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rubi06_01_12Rule021SinhOfBinomialOverXExpansion_holds_real : rubi06_01_12Rule021SinhOfBinomialOverXExpansion.HoldsForAllExponents .real :=
  rubi06_01_12Rule021SinhOfBinomialOverXExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_12Rule021SinhOfBinomialOverXExpansion_holds_complex : rubi06_01_12Rule021SinhOfBinomialOverXExpansion.HoldsForAllExponents .complex :=
  rubi06_01_12Rule021SinhOfBinomialOverXExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.12 #20: splitting into two integrals. -/
theorem rubi06_01_12Rule022CoshOfBinomialOverXExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule022CoshOfBinomialOverXExpansion.conditions
      rubi06_01_12Rule022CoshOfBinomialOverXExpansion.body rubi06_01_12Rule022CoshOfBinomialOverXExpansion.result
      rubi06_01_12Rule022CoshOfBinomialOverXExpansion.integrals := by
  intro env _ t hF
  simp [rubi06_01_12Rule022CoshOfBinomialOverXExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  have hdh2 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hdh3 : I.fnDefined UnaryOperation.cosh c := fc.cosh_def _
  have hdh4 : I.fnDefined UnaryOperation.sinh c := fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 hb3 h1 h2
  have hx1 := fc.sinh_add_and_cosh_add (c + d * P.pow t n) c (d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  have hsc2 := fc.hsq (d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (d * P.pow t n) = sh2 at *
  generalize I.fn UnaryOperation.cosh (d * P.pow t n) = ch2 at *
  have hsc4 := fc.hsq c
  generalize I.fn UnaryOperation.sinh c = sh3 at *
  generalize I.fn UnaryOperation.cosh c = ch3 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rubi06_01_12Rule022CoshOfBinomialOverXExpansion_holds_real : rubi06_01_12Rule022CoshOfBinomialOverXExpansion.HoldsForAllExponents .real :=
  rubi06_01_12Rule022CoshOfBinomialOverXExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_12Rule022CoshOfBinomialOverXExpansion_holds_complex : rubi06_01_12Rule022CoshOfBinomialOverXExpansion.HoldsForAllExponents .complex :=
  rubi06_01_12Rule022CoshOfBinomialOverXExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 6.1.12 #7: splitting into two integrals. -/
theorem rubi06_01_12Rule009SinhOfBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule009SinhOfBinomialExpansion.conditions
      rubi06_01_12Rule009SinhOfBinomialExpansion.body rubi06_01_12Rule009SinhOfBinomialExpansion.result
      rubi06_01_12Rule009SinhOfBinomialExpansion.integrals := by
  intro env _ t hF
  simp [rubi06_01_12Rule009SinhOfBinomialExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hb1 hb2 h1 h2
  have hx1 := fc.exp_eq_cosh_add_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_eq_cosh_sub_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rubi06_01_12Rule009SinhOfBinomialExpansion_holds_real : rubi06_01_12Rule009SinhOfBinomialExpansion.HoldsForAllExponents .real :=
  rubi06_01_12Rule009SinhOfBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_12Rule009SinhOfBinomialExpansion_holds_complex : rubi06_01_12Rule009SinhOfBinomialExpansion.HoldsForAllExponents .complex :=
  rubi06_01_12Rule009SinhOfBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 6.1.12 #8: splitting into two integrals. -/
theorem rubi06_01_12Rule010CoshOfBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule010CoshOfBinomialExpansion.conditions
      rubi06_01_12Rule010CoshOfBinomialExpansion.body rubi06_01_12Rule010CoshOfBinomialExpansion.result
      rubi06_01_12Rule010CoshOfBinomialExpansion.integrals := by
  intro env _ t hF
  simp [rubi06_01_12Rule010CoshOfBinomialExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hb1 hb2 h1 h2
  have hx1 := fc.exp_eq_cosh_add_sinh (c + d * P.pow t n) (c + d * P.pow t n) (by ring)
  have hx2 := fc.exp_neg_eq_cosh_sub_sinh (-c + (-(d * P.pow t n))) (c + d * P.pow t n) (by ring)
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  have hex2 := fc.exp_ne (-c + (-(d * P.pow t n)))
  generalize I.exp (-c + (-(d * P.pow t n))) = ex1 at *
  have hex3 := fc.exp_ne (c + d * P.pow t n)
  generalize I.exp (c + d * P.pow t n) = ex2 at *
  generalize P.pow t n = W1 at *
  field_simp
  grind

theorem rubi06_01_12Rule010CoshOfBinomialExpansion_holds_real : rubi06_01_12Rule010CoshOfBinomialExpansion.HoldsForAllExponents .real :=
  rubi06_01_12Rule010CoshOfBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_01_12Rule010CoshOfBinomialExpansion_holds_complex : rubi06_01_12Rule010CoshOfBinomialExpansion.HoldsForAllExponents .complex :=
  rubi06_01_12Rule010CoshOfBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi06_01_12Rule015PowerOfLinearInSinhOfBinomialInLinearUnevaluated_holds_real : rubi06_01_12Rule015PowerOfLinearInSinhOfBinomialInLinearUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_12Rule015PowerOfLinearInSinhOfBinomialInLinearUnevaluated_holds_complex : rubi06_01_12Rule015PowerOfLinearInSinhOfBinomialInLinearUnevaluated.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_12Rule016PowerOfLinearInCoshOfBinomialInLinearUnevaluated_holds_real : rubi06_01_12Rule016PowerOfLinearInCoshOfBinomialInLinearUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_12Rule016PowerOfLinearInCoshOfBinomialInLinearUnevaluated_holds_complex : rubi06_01_12Rule016PowerOfLinearInCoshOfBinomialInLinearUnevaluated.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 2) rfl)

theorem rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitution .complex :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 2) rfl)

theorem rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 2) rfl)

theorem rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitution .complex :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 2) rfl)

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi06_01_12Rule023XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi06_01_12Rule023XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.x rubi06_01_12Rule023XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.conditions rubi06_01_12Rule023XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.body rubi06_01_12Rule023XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.result
      rubi06_01_12Rule023XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.integrals rubi06_01_12Rule023XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi06_01_12Rule023XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_01_12Rule023XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution .real :=
  rubi06_01_12Rule023XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi06_01_12Rule023XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_01_12Rule023XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution .complex :=
  rubi06_01_12Rule023XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi06_01_12Rule024XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi06_01_12Rule024XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.x rubi06_01_12Rule024XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.conditions rubi06_01_12Rule024XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.body rubi06_01_12Rule024XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.result
      rubi06_01_12Rule024XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.integrals rubi06_01_12Rule024XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi06_01_12Rule024XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi06_01_12Rule024XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution .real :=
  rubi06_01_12Rule024XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi06_01_12Rule024XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi06_01_12Rule024XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution .complex :=
  rubi06_01_12Rule024XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi
