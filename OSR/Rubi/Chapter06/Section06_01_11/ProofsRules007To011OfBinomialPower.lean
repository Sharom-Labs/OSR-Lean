module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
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

theorem rubi06_01_11Rule007BinomialPowerTimesSinhRewriting_holds_real_integer_exponents : rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.conditions rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.body rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.result rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn'] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn'] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0
    simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn']
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])

theorem rubi06_01_11Rule007BinomialPowerTimesSinhRewriting_holds_complex_integer_exponents : rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.conditions rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.body rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.result rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn'] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule007BinomialPowerTimesSinhRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn'] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0
    simp [rubi06_01_11Rule007BinomialPowerTimesSinhRewriting, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn']
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])

theorem rubi06_01_11Rule008BinomialPowerTimesCoshRewriting_holds_real_integer_exponents : rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.conditions rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.body rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.result rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn'] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn'] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0
    simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, eval, FieldInterpretation.real, hk_n, hk_p, hnp, hpn, hmn, hmn']
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])

theorem rubi06_01_11Rule008BinomialPowerTimesCoshRewriting_holds_complex_integer_exponents : rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.conditions rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.body rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.result rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq_some_iff _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn'] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0)
    have hA := Section06_01_11.reversed_binomial_ne_zero (env "a") (env "b") w kn hw0
    tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.integrals.map (·.1)) Φ "x" w) rubi06_01_11Rule008BinomialPowerTimesCoshRewriting.result) = Φ "I1" := by
      funext w; simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn'] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0
    simp [rubi06_01_11Rule008BinomialPowerTimesCoshRewriting, eval, FieldInterpretation.complex, hk_n, hk_p, hnp, hpn, hmn, hmn']
    first
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0])
      | (left; rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (rw [Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow _ _ _ _ _ ht0]; simp [zpow_neg])

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.1.11 #9: rewriting as the same integral. -/
theorem rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated.conditions
      rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated.body rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated.result
      rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated_holds_real : rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated.HoldsForAllExponents .real :=
  rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated_holds_complex : rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule009BinomialPowerTimesSinhUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #10: rewriting as the same integral. -/
theorem rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated.conditions
      rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated.body rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated.result
      rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated_holds_real : rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated.HoldsForAllExponents .real :=
  rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated_holds_complex : rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule010BinomialPowerTimesCoshUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #11: rewriting as another integral. -/
theorem rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting.conditions
      rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting.body rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting.result
      rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting_holds_real : rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting_holds_complex : rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule011XPowerTimesBinomialPowerTimesSinhRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi
