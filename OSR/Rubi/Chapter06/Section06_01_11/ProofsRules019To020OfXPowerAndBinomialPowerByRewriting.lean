module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter06.Section06_01_11.StatedRules001To022
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter06.Section06_01_11.Lemmas.ReversedBinomials

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting_holds_real_integer_exponents : rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.conditions rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.body rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.result rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hk_m] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hkm : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hmnp : intValue? (env "m" + env "n" * env "p") = some (km + kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkm, hkn, hkp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0
    simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp]
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)

theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting_holds_complex_integer_exponents : rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.conditions rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.body rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.result rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hk_m] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hkm : env "m" = (km : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hmnp : intValue? (env "m" + env "n" * env "p") = some (km + kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkm, hkn, hkp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0
    simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp]
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)

theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting_holds_real_integer_exponents : rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.conditions rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.body rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.result rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hk_m] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hkm : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hmnp : intValue? (env "m" + env "n" * env "p") = some (km + kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkm, hkn, hkp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0
    simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp]
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)

theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting_holds_complex_integer_exponents : rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.conditions rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.body rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.result rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hk_m] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hkm : env "m" = (km : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hmnp : intValue? (env "m" + env "n" * env "p") = some (km + kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkm, hkn, hkp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0
    simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp]
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.1.11 #19: reversing a binomial with integer exponents. -/
theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.conditions
      rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.body rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.result
      rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨⟨j, hj⟩, -, ⟨k, hk⟩, -⟩ := hcs
  have hj := (I.toInt?_eq _ _).1 hj
  have hk := (I.toInt?_eq _ _).1 hk
  subst hj hk
  have e1 : m + (k : 𝕜) * j = m + ((k * j : ℤ) : 𝕜) := by push_cast; ring
  have e2 : -(k : 𝕜) = ((-k : ℤ) : 𝕜) := by push_cast; ring
  have hB (x : 𝕜) (hx : x ≠ 0) : b + a * x ^ (-k) = (a + b * x ^ k) * (x ^ k)⁻¹ := by
    rw [zpow_neg, add_mul, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero k hx)]
    ring
  rw [e1, e2]
  simp only [K.pow_int] at *
  refine ⟨⟨⟨hb1.mono fun x h => K.shift_defined _ _ _ h,
    hb1.mono fun x h => K.int_defined _ _ (K.ne_zero _ _ h), (hb1.and hb3).mono fun x h =>
      K.int_defined _ _ ?_⟩, hb4⟩, fun Φ h1 => h1.congr_deriv ?_⟩
  · have hx := K.ne_zero _ _ h.1
    rw [hB x hx]
    exact mul_ne_zero (K.ne_zero _ _ h.2) (inv_ne_zero (zpow_ne_zero k hx))
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  rw [hB t ht, K.pow_add_int _ _ _ ht, mul_zpow, inv_zpow, ← zpow_mul]
  field_simp

theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting_holds_real : rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting_holds_complex : rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule019XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 6.1.11 #20: reversing a binomial with integer exponents. -/
theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.conditions
      rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.body rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.result
      rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨⟨j, hj⟩, -, ⟨k, hk⟩, -⟩ := hcs
  have hj := (I.toInt?_eq _ _).1 hj
  have hk := (I.toInt?_eq _ _).1 hk
  subst hj hk
  have e1 : m + (k : 𝕜) * j = m + ((k * j : ℤ) : 𝕜) := by push_cast; ring
  have e2 : -(k : 𝕜) = ((-k : ℤ) : 𝕜) := by push_cast; ring
  have hB (x : 𝕜) (hx : x ≠ 0) : b + a * x ^ (-k) = (a + b * x ^ k) * (x ^ k)⁻¹ := by
    rw [zpow_neg, add_mul, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero k hx)]
    ring
  rw [e1, e2]
  simp only [K.pow_int] at *
  refine ⟨⟨⟨hb1.mono fun x h => K.shift_defined _ _ _ h,
    hb1.mono fun x h => K.int_defined _ _ (K.ne_zero _ _ h), (hb1.and hb3).mono fun x h =>
      K.int_defined _ _ ?_⟩, hb4⟩, fun Φ h1 => h1.congr_deriv ?_⟩
  · have hx := K.ne_zero _ _ h.1
    rw [hB x hx]
    exact mul_ne_zero (K.ne_zero _ _ h.2) (inv_ne_zero (zpow_ne_zero k hx))
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  rw [hB t ht, K.pow_add_int _ _ _ ht, mul_zpow, inv_zpow, ← zpow_mul]
  field_simp

theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting_holds_real : rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting_holds_complex : rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule020XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
