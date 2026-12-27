module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02.Lemmas
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules039To067AndVersion4_16Rules011To012WithPowersOfBinomialAndTrinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.body rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.integrals := by
  intro env hc t hF
  have hmn : env "mn" = -1 * env "n" := by
    have h := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))) (by simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n, hk_p] at h
  rcases hk_q : I.toInt? (env "q") with _ | l
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n, hk_p, hk_q] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have emn : I.toInt? (env "mn") = some (-j) := (I.toInt?_eq _ _).2 (by rw [hmn, h_n]; push_cast; ring)
  have e2n : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have esn0 : I.toInt? (-1 * env "n" * env "p") = some (-(1 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn1 : I.toInt? (-(env "n" * env "p")) = some (-(1 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have e0 : I.toInt? (0 : 𝕜) = some 0 := (I.toInt?_eq _ _).2 (by simp)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.body →
      (j ≠ 0 → w ≠ 0) ∧ (l < 0 → env "d" + env "e" * w ^ j ≠ 0) ∧ (k < 0 → env "a" + env "b" * (w ^ j)⁻¹ + env "c" * w ^ j ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, hk_n, hk_p, hk_q, emn, e2n, esn0, esn1, e0, Toolkit.toInt_two] at h
    refine ⟨fun hj => ?_, ?_, ?_⟩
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
  · simp only [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    have hQ : k < 0 → env "b" + env "a" * w ^ j + env "c" * w ^ (2 * j) ≠ 0 := by
      intro hk h0; apply h3 hk; rw [hPQ w h1, h0, mul_zero]
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp [Defined, eval, hk_n, hk_p, hk_q, emn, e2n, esn0, esn1, e0, Toolkit.toInt_two, h_n, h_p, FieldInterpretation.toInt?_cast] at hQ h2 ⊢
      first | done | simp (config := {contextual := true}) [hQ, h2]
    · have hw0 := h1 hj
      simp (config := {contextual := true}) [Defined, eval, hk_n, hk_p, hk_q, emn, e2n, esn0, esn1, e0, Toolkit.toInt_two, hw0, hQ, h2]
      done
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, -, -⟩ := hBody t hF.self_of_nhds
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.result) = Φ "I1" := by
      funext w; simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, eval, assignmentWithIntegralValues]
    have heq : eval I (Function.update env "x" t) rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.body =
        eval I (Function.update env "x" t) (rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.integrals.head!).2 := by
      simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, eval, hk_n, hk_p, hk_q, emn, e2n, esn0, esn1, e0, Toolkit.toInt_two]
      rw [hPQ t h1, mul_zpow, inv_zpow, ← zpow_mul]
      rcases eq_or_ne j 0 with hj | hj
      · subst hj; simp [h_n, h_p, e0]
      · have ht0 := h1 hj
        first | ring1 | (rw [zpow_add₀ ht0, zpow_neg]; ring1) | (rw [zpow_sub₀ ht0]; ring1) | (simp [zpow_sub₀ ht0]; ring1)
    rw [hfun, heq]
    simpa [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting] using hΦ

theorem rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_real_integer_exponents : rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.Holds .real := rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_complex_integer_exponents : rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.Holds .complex := rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting with NeQ[d, 0]; NeQ[e, 0] -/
def rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n")))) (.var "r"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n")))) (.var "r"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "q", "r", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9172
  description := "rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting with NeQ[d, 0]; NeQ[e, 0]"
  provenance := Section01_02.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:50" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#50"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.conditions rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.body rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.result rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  have heq : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_q : I.toInt? (env "q") with _ | kq
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, Defined, eval, hk_q] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, Defined, eval, hk_q, hk_n] at h
  rcases hk_r : I.toInt? (env "r") with _ | kr
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, Defined, eval, hk_q, hk_n, hk_r] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, Defined, eval, hk_q, hk_n, hk_r, hk_p] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have h_q : env "q" = (kq : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have epq : I.toInt? (env "p" + env "q") = some (k + kq) := (I.toInt?_eq _ _).2 (by rw [h_p, h_q]; push_cast; ring)
  have hQ : ∀ w : 𝕜, (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2) = (env "d" + env "e" * w ^ j) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ j) := by
    intro w
    field_simp
    first | linear_combination (-(w ^ j)) * heq | linear_combination (w ^ j) * heq | linear_combination (-(w ^ j) * env "d" * env "e") * heq | linear_combination (w ^ j * env "d" * env "e") * heq
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (kq < 0 → (env "d" + env "e" * w ^ j) ≠ 0) ∧ (kr < 0 → (env "f" + env "g" * w ^ j) ≠ 0) ∧ (k < 0 → (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, Defined, eval, hk_q, hk_n, hk_r, hk_p, e2, hsq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2.2, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hBody w hw
    have hD : k + kq < 0 → (env "d" + env "e" * w ^ j) ≠ 0 := by
      intro h
      by_cases hq : kq < 0
      · exact h2 hq
      · have := h4 (by omega); rw [hQ w] at this; exact left_ne_zero_of_mul this
    have hE : k < 0 → (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ j) ≠ 0 := by
      intro h; have := h4 h; rw [hQ w] at this; exact right_ne_zero_of_mul this
    simp [Defined, eval, hk_n, hk_r, hk_p, epq, Toolkit.toInt_neg_one, hd, he]
    exact ⟨⟨⟨h1, hD⟩, h1, h3⟩, h1, hE⟩
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, Defined]
  · simp only [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.result) = Φ "I1" := by
      funext w; simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨h1, h2, h3, h4⟩ := hBody t hF.self_of_nhds
    have hadd : (env "d" + env "e" * t ^ j) ^ (k + kq) = (env "d" + env "e" * t ^ j) ^ k * (env "d" + env "e" * t ^ j) ^ kq := by
      by_cases hD0 : (env "d" + env "e" * t ^ j) = 0
      · have hkq : 0 ≤ kq := by by_contra h; exact h2 (by omega) hD0
        have hk' : 0 ≤ k := by
          by_contra h
          have := h4 (by omega); rw [hQ t, hD0, zero_mul] at this; exact this rfl
        rcases em (k + kq = 0) with h0 | h0
        · have : k = 0 := by omega
          have : kq = 0 := by omega
          subst_vars; simp
        · exact zpow_add' (Or.inr (Or.inl h0))
      · exact zpow_add₀ hD0 _ _
    have key : (env "d" + env "e" * t ^ j) ^ (k + kq) * (env "f" + env "g" * t ^ j) ^ kr * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ j) ^ k = (env "d" + env "e" * t ^ j) ^ kq * (env "f" + env "g" * t ^ j) ^ kr * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ k := by
      rw [hQ t, mul_zpow, hadd]
      ring
    simpa [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, eval, hk_q, hk_n, hk_r, hk_p, e2, epq, hsq, Toolkit.toInt_neg_one] using key

theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.Holds .real := rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.Holds .complex := rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #50: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`, with a third factor. -/
theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.conditions
      rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.body
      rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.result rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "p" = p, env "q" = q, env "r" = r, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, h0, ⟨k, hk⟩, hd, he⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hG⟩, hN2, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x n + c * P.pow x (2 * n) =
      (d + e * P.pow x n) * (a * d⁻¹ + c * e⁻¹ * P.pow x n) := by
    rw [(double_and_negative_power_values K combine h).2.2.1]
    field_simp
    linear_combination -P.pow x n * h0
  have hDk := hD.mono fun x hx => K.defined_add_int k hx
  simp only [add_comm q] at hDk
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * P.pow x n) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [add_comm (k : 𝕜), K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int,
    factor t hN.self_of_nhds, mul_zpow]
  ring

theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_real : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_complex : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- #47: `a + b x^(-n) + c x^n = x^(-n) (b + a x^n + c x^(2 n))`. -/
theorem rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.conditions
      rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.body
      rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "n" = n, env "mn" = mn at *
  obtain ⟨rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x (-n) + c * P.pow x n =
      P.pow x n ^ (-1 : ℤ) * (b + a * P.pow x n + c * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := double_and_negative_power_values K combine h
    simp only [h1, h2, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : -(n * k) = ((0 : ℤ) : 𝕜) + n * ((-1 * k : ℤ) : 𝕜) := by push_cast; ring
  have hzero (x : 𝕜) (h : P.powDefined x n) := K.int_defined x 0 (K.ne_zero _ _ h)
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (-(n * k)) := by
    rw [hexp]
    filter_upwards [hN] with x h using (combine x _ n _ (hzero x h) h).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (double_and_negative_power_values K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (b + a * P.pow x n + c * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t _ n _ (hzero t hn) hn).2, K.pow_int, K.pow_int, K.pow_int, factor t hn,
    mul_zpow, ← zpow_mul, zpow_zero]
  ring

theorem rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_real : rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_03Rule057BinomialPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewriting, rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Rule060TwoBinomialPowersTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents
