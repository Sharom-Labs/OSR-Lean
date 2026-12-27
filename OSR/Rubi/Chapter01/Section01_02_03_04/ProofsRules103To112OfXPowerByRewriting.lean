module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules065To103OfXPowerWithFurtherReductions
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules112To115AndUnreleasedRules119To120AndVersion4_16Rules011To084OfXPowerWithGeneralForms
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.integrals := by
  intro env hc t hF
  have hmn2 : env "mn2" = -2 * env "n" := by
    have h := hc (.eq (.var "mn2") (.app2 .mul (.int (-2)) (.var "n"))) (by simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, Defined, eval, hk_n, hk_p] at h
  rcases hk_q : I.toInt? (env "q") with _ | l
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, Defined, eval, hk_n, hk_p, hk_q] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have emn2 : I.toInt? (env "mn2") = some (-(2 * j)) := (I.toInt?_eq _ _).2 (by rw [hmn2, h_n]; push_cast; ring)
  have e2n : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have esn0 : I.toInt? (-2 * env "n" * env "p") = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn1 : I.toInt? (-(2 * env "n" * env "p")) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn2 : I.toInt? (-(env "n" * env "p" * 2)) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn3 : I.toInt? (-(2 * (env "n" * env "p"))) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn4 : I.toInt? (-(env "n" * (env "p" * 2))) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have e0 : I.toInt? (0 : 𝕜) = some 0 := (I.toInt?_eq _ _).2 (by simp)
  rcases hk_m : I.toInt? (env "m") with _ | mm
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, Defined, eval, hk_n, hk_p, hk_q, hk_m] at h
  have h_m : env "m" = (mm : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have emk0 : I.toInt? (env "m" + -2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk1 : I.toInt? (env "m" + -(2 * env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk2 : I.toInt? (env "m" + -(env "n" * env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk3 : I.toInt? (env "m" + -(2 * (env "n" * env "p"))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk4 : I.toInt? (env "m" + -(env "n" * (env "p" * 2))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk5 : I.toInt? (env "m" - 2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk6 : I.toInt? (env "m" - env "n" * env "p" * 2) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk7 : I.toInt? (env "m" - 2 * (env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk8 : I.toInt? (env "m" - env "n" * (env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk0 : I.toInt? (env "m" + -2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk1 : I.toInt? (env "m" + -(2 * env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk2 : I.toInt? (env "m" + -(env "n" * env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk3 : I.toInt? (env "m" + -(2 * (env "n" * env "p"))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk4 : I.toInt? (env "m" + -(env "n" * (env "p" * 2))) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk5 : I.toInt? (env "m" - 2 * env "n" * env "p") = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk6 : I.toInt? (env "m" - env "n" * env "p" * 2) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk7 : I.toInt? (env "m" - 2 * (env "n" * env "p")) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk8 : I.toInt? (env "m" - env "n" * (env "p" * 2)) = some (mm - 2 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.body →
      (j ≠ 0 → w ≠ 0) ∧ (l < 0 → env "d" + env "e" * w ^ j ≠ 0) ∧ (k < 0 → env "a" + env "c" * (w ^ (2 * j))⁻¹ ≠ 0) ∧ (mm < 0 → w ≠ 0) := by
    intro w h
    simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, Defined, eval, hk_n, hk_p, hk_q, hk_m, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two] at h
    refine ⟨fun hj => ?_, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hj with hj' | hj' <;> simp_all
    all_goals simp_all
  have hPQ : ∀ w : 𝕜, (j ≠ 0 → w ≠ 0) → env "a" + env "c" * (w ^ (2 * j))⁻¹ = (w ^ (2 * j))⁻¹ * (env "c" + env "a" * w ^ (2 * j)) := by
    intro w hw
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp; ring
    · have hw0 := hw hj
      have hy : w ^ j ≠ 0 := zpow_ne_zero _ hw0
      rw [show w ^ (2 * j) = (w ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast]
      generalize w ^ j = y at hy ⊢
      field_simp
      ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    have hQ : k < 0 → env "c" + env "a" * w ^ (2 * j) ≠ 0 := by
      intro hk h0; apply h3 hk; rw [hPQ w h1, h0, mul_zero]
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp [Defined, eval, hk_n, hk_p, hk_q, hk_m, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two, h_n, h_p, FieldInterpretation.toInt?_cast] at hQ h2 ⊢
      first | done | simp (config := {contextual := true}) [hQ, h2, h4]
    · have hw0 := h1 hj
      simp (config := {contextual := true}) [Defined, eval, hk_n, hk_p, hk_q, hk_m, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two, hw0, hQ, h2]
      done
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, -, -, -⟩ := hBody t hF.self_of_nhds
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.integrals.map (·.1)) Φ "x" w) rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.result) = Φ "I1" := by
      funext w; simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, eval, assignmentWithIntegralValues]
    have heq : eval I (Function.update env "x" t) rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.body =
        eval I (Function.update env "x" t) (rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.integrals.head!).2 := by
      simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, eval, hk_n, hk_p, hk_q, hk_m, emn2, e2n, esn0, esn1, esn2, esn3, esn4, emk0, emk1, emk2, emk3, emk4, emk5, emk6, emk7, emk8, e0, Toolkit.toInt_two]
      rw [hPQ t h1, mul_zpow, inv_zpow, ← zpow_mul]
      rcases eq_or_ne j 0 with hj | hj
      · subst hj; simp [h_n, h_p, e0]
      · have ht0 := h1 hj
        first | ring1 | (rw [zpow_add₀ ht0, zpow_neg]; ring1) | (rw [zpow_sub₀ ht0]; ring1) | (simp [zpow_sub₀ ht0]; ring1)
    rw [hfun, heq]
    simpa [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting] using hΦ

theorem rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.body rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.integrals := by
  intro env hc t hF
  have hmn : env "mn" = -1 * env "n" := by
    have h := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))) (by simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n, hk_p] at h
  rcases hk_q : I.toInt? (env "q") with _ | l
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n, hk_p, hk_q] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have emn : I.toInt? (env "mn") = some (-j) := (I.toInt?_eq _ _).2 (by rw [hmn, h_n]; push_cast; ring)
  have e2n : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have esn0 : I.toInt? (-1 * env "n" * env "p") = some (-(1 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn1 : I.toInt? (-(env "n" * env "p")) = some (-(1 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have e0 : I.toInt? (0 : 𝕜) = some 0 := (I.toInt?_eq _ _).2 (by simp)
  rcases hk_m : I.toInt? (env "m") with _ | mm
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n, hk_p, hk_q, hk_m] at h
  have h_m : env "m" = (mm : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have emk0 : I.toInt? (env "m" + -1 * env "n" * env "p") = some (mm - 1 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk1 : I.toInt? (env "m" + -(env "n" * env "p")) = some (mm - 1 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk2 : I.toInt? (env "m" - env "n" * env "p") = some (mm - 1 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk0 : I.toInt? (env "m" + -1 * env "n" * env "p") = some (mm - 1 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk1 : I.toInt? (env "m" + -(env "n" * env "p")) = some (mm - 1 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have emk2 : I.toInt? (env "m" - env "n" * env "p") = some (mm - 1 * j * k) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n, h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.body →
      (j ≠ 0 → w ≠ 0) ∧ (l < 0 → env "d" + env "e" * w ^ j ≠ 0) ∧ (k < 0 → env "a" + env "b" * (w ^ j)⁻¹ + env "c" * w ^ j ≠ 0) ∧ (mm < 0 → w ≠ 0) := by
    intro w h
    simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n, hk_p, hk_q, hk_m, emn, e2n, esn0, esn1, emk0, emk1, emk2, e0, Toolkit.toInt_two] at h
    refine ⟨fun hj => ?_, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hj with hj' | hj' <;> simp_all
    all_goals simp_all
  have hPQ : ∀ w : 𝕜, (j ≠ 0 → w ≠ 0) → env "a" + env "b" * (w ^ j)⁻¹ + env "c" * w ^ j = (w ^ j)⁻¹ * (env "b" + env "a" * w ^ j + env "c" * w ^ (2 * j)) := by
    intro w hw
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp; ring
    · have hw0 := hw hj
      have hy : w ^ j ≠ 0 := zpow_ne_zero _ hw0
      rw [show w ^ (2 * j) = (w ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast]
      generalize w ^ j = y at hy ⊢
      field_simp
      ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    have hQ : k < 0 → env "b" + env "a" * w ^ j + env "c" * w ^ (2 * j) ≠ 0 := by
      intro hk h0; apply h3 hk; rw [hPQ w h1, h0, mul_zero]
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp [Defined, eval, hk_n, hk_p, hk_q, hk_m, emn, e2n, esn0, esn1, emk0, emk1, emk2, e0, Toolkit.toInt_two, h_n, h_p, FieldInterpretation.toInt?_cast] at hQ h2 ⊢
      first | done | simp (config := {contextual := true}) [hQ, h2, h4]
    · have hw0 := h1 hj
      simp (config := {contextual := true}) [Defined, eval, hk_n, hk_p, hk_q, hk_m, emn, e2n, esn0, esn1, emk0, emk1, emk2, e0, Toolkit.toInt_two, hw0, hQ, h2]
      done
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, -, -, -⟩ := hBody t hF.self_of_nhds
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.integrals.map (·.1)) Φ "x" w) rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.result) = Φ "I1" := by
      funext w; simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, eval, assignmentWithIntegralValues]
    have heq : eval I (Function.update env "x" t) rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.body =
        eval I (Function.update env "x" t) (rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.integrals.head!).2 := by
      simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, eval, hk_n, hk_p, hk_q, hk_m, emn, e2n, esn0, esn1, emk0, emk1, emk2, e0, Toolkit.toInt_two]
      rw [hPQ t h1, mul_zpow, inv_zpow, ← zpow_mul]
      rcases eq_or_ne j 0 with hj | hj
      · subst hj; simp [h_n, h_p, e0]
      · have ht0 := h1 hj
        first | ring1 | (rw [zpow_add₀ ht0, zpow_neg]; ring1) | (rw [zpow_sub₀ ht0]; ring1) | (simp [zpow_sub₀ ht0]; ring1)
    rw [hfun, heq]
    simpa [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting] using hΦ

theorem rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.Holds .real := rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.Holds .complex := rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_real_integer_exponents : rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.Holds .real := rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_complex_integer_exponents : rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.Holds .complex := rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #93: `a + c x^(-2 n) = x^(-2 n) (c + a x^(2 n))`. -/
theorem rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.conditions
      rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.body
      rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p, env
    "q" = q, env "n" = n, env "mn2" = mn2 at *
  obtain ⟨rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hX, hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + c * P.pow x (-(2 * n)) =
      P.pow x n ^ (-2 : ℤ) * (c + a * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := double_and_negative_power_values K combine h
    simp only [h2, h3, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : m + -(2 * n * k) = m + n * ((-2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -(2 * n * k)) := by
    rw [hexp]
    filter_upwards [hX, hN] with x h₁ h₂ using (combine x m n _ h₁ h₂).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (double_and_negative_power_values K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (c + a * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t m n _ hX.self_of_nhds hn).2, K.pow_int, K.pow_int, factor t hn, mul_zpow,
    ← zpow_mul]
  ring

theorem rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_real : rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_complex : rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule103XPowerTimesTwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

omit [CharZero 𝕜] in
/-- #100: `a + b x^(-n) + c x^n = x^(-n) (b + a x^n + c x^(2 n))`. -/
theorem rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.conditions
      rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.body
      rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q, env "n" = n, env "mn" = mn at *
  obtain ⟨rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hX, hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x (-n) + c * P.pow x n =
      P.pow x n ^ (-1 : ℤ) * (b + a * P.pow x n + c * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := double_and_negative_power_values K combine h
    simp only [h1, h2, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : m + -(n * k) = m + n * ((-1 * k : ℤ) : 𝕜) := by push_cast; ring
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -(n * k)) := by
    rw [hexp]
    filter_upwards [hX, hN] with x h₁ h₂ using (combine x m n _ h₁ h₂).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (double_and_negative_power_values K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (b + a * P.pow x n + c * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t m n _ hX.self_of_nhds hn).2, K.pow_int, K.pow_int, factor t hn, mul_zpow,
    ← zpow_mul]
  ring

theorem rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_real : rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule112XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

end

end OSR.Rubi
