module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules039To067AndVersion4_16Rules011To012WithPowersOfBinomialAndTrinomial
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.var "q"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "q", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 5300
  description := "RUBI 1.2.3.3 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:11" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#11"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.body
    rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.result rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  have hn2e : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn] at h
  rcases hkkn2 : intValue? (env "n2") with _ | kn2
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkn2] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkn2, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkn2, hkkp, hkkq] at h
  have epq : intValue? (env "p" + env "q") = some (kp + kq) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkq,
        (intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kn2 < 0 → w ≠ 0) ∧ (kq < 0 → env "d" + env "e" * w ^ kn ≠ 0) ∧
          (kp < 0 → env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkn2, hkkp, hkkq] at h ⊢
    tauto
  have hn2 : kn2 = kn * 2 := by
    have h := hn2e
    rw [(intValue?_eq_some_iff _ _).1 hkkn2, (intValue?_eq_some_iff _ _).1 hkkn] at h
    have h' : ((kn2 : ℤ) : ℝ) = ((kn * 2 : ℤ) : ℝ) := by push_cast; rw [h]; ring
    exact_mod_cast h'
  have hX2 : ∀ w : ℝ, w ^ kn2 = (w ^ kn) ^ 2 := by
    intro w
    rw [hn2, zpow_mul]
    norm_num
  have hfac : ∀ w, env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 = (env "d" + env "e" * w ^ kn) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn) := by
    intro w
    rw [hX2 w]
    generalize w ^ kn = Y
    field_simp
    first
    | linear_combination Y * hrel
    | linear_combination (-Y) * hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hw2, hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 ≠ 0 → env "d" + env "e" *
        w ^ kn ≠ 0 ∧ env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : kq + kp < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => by
      by_cases hm : kq < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f1' : kp + kq < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => f1 (by omega)
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, FieldInterpretation.real, hkkn, hkkp, epq, Toolkit.intValue_real_neg_one] at hw0 hw2 hL hQ f1 f1' f2 ⊢
    clear hfac hX2 hD hF hc hw hQLM
    repeat' constructor
    all_goals assumption
  · filter_upwards with w
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ kn) ^ (kp + kq) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkkn, hkkp, epq, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.body =
        (env "d" + env "e" * t ^ kn) ^ kq *
        (env "a" + env "b" * t ^ kn + env "c" * t ^ kn2) ^ kp := by
      simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, eval, FieldInterpretation.real, hkkn, hkkn2, hkkp, hkkq]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨-, -, hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "b" * t ^ kn + env "c" * t ^ kn2 ≠ 0 → env "d" + env "e" *
        t ^ kn ≠ 0 ∧ env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t ^ kn) ^ kq * (env "d" + env "e" * t ^ kn) ^ kp =
        (env "d" + env "e" * t ^ kn) ^ (kp + kq) := by
      rw [show kp + kq = kq + kp by ring]
      apply Toolkit.zpow_mul_zpow_of
      by_cases hL0 : env "d" + env "e" * t ^ kn = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow (env "d" + env "e" * t ^ kn), ← hmerge]
    ring

theorem rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.body
    rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.result rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  have hn2e : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn] at h
  rcases hkkn2 : intValue? (env "n2") with _ | kn2
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkn2] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkn2, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkn2, hkkp, hkkq] at h
  have epq : intValue? (env "p" + env "q") = some (kp + kq) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkq,
        (intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kn2 < 0 → w ≠ 0) ∧ (kq < 0 → env "d" + env "e" * w ^ kn ≠ 0) ∧
          (kp < 0 → env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkn2, hkkp, hkkq] at h ⊢
    tauto
  have hn2 : kn2 = kn * 2 := by
    have h := hn2e
    rw [(intValue?_eq_some_iff _ _).1 hkkn2, (intValue?_eq_some_iff _ _).1 hkkn] at h
    have h' : ((kn2 : ℤ) : ℂ) = ((kn * 2 : ℤ) : ℂ) := by push_cast; rw [h]; ring
    exact_mod_cast h'
  have hX2 : ∀ w : ℂ, w ^ kn2 = (w ^ kn) ^ 2 := by
    intro w
    rw [hn2, zpow_mul]
    norm_num
  have hfac : ∀ w, env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 = (env "d" + env "e" * w ^ kn) *
      (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn) := by
    intro w
    rw [hX2 w]
    generalize w ^ kn = Y
    field_simp
    first
    | linear_combination Y * hrel
    | linear_combination (-Y) * hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hw2, hL, hQ⟩ := hD w hw
    have hQLM : env "a" + env "b" * w ^ kn + env "c" * w ^ kn2 ≠ 0 → env "d" + env "e" *
        w ^ kn ≠ 0 ∧ env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ kn ≠ 0 := fun h => by
      rw [hfac w] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have f1 : kq + kp < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => by
      by_cases hm : kq < 0
      · exact hL hm
      · exact (hQLM (hQ (by omega))).1
    have f1' : kp + kq < 0 → env "d" + env "e" * w ^ kn ≠ 0 := fun h => f1 (by omega)
    have f2 := fun h => (hQLM (hQ h)).2
    simp [Defined, eval, FieldInterpretation.complex, hkkn, hkkp, epq, Toolkit.intValue_complex_neg_one] at hw0 hw2 hL hQ f1 f1' f2 ⊢
    clear hfac hX2 hD hF hc hw hQLM
    repeat' constructor
    all_goals assumption
  · filter_upwards with w
    simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ kn) ^ (kp + kq) *
        (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn) ^ kp) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkkn, hkkp, epq, Toolkit.intValue_complex_neg_one]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.result) = fun w => Φ "I1" w := by
      funext w
      simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.body =
        (env "d" + env "e" * t ^ kn) ^ kq *
        (env "a" + env "b" * t ^ kn + env "c" * t ^ kn2) ^ kp := by
      simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, eval, FieldInterpretation.complex, hkkn, hkkn2, hkkp, hkkq]
    rw [hfun, hEF]
    refine hΦ'.congr_deriv ?_
    obtain ⟨-, -, hL, hQ⟩ := hD t hF.self_of_nhds
    have hQLM : env "a" + env "b" * t ^ kn + env "c" * t ^ kn2 ≠ 0 → env "d" + env "e" *
        t ^ kn ≠ 0 ∧ env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * t ^ kn ≠ 0 := fun h => by
      rw [hfac t] at h
      exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
    have hmerge : (env "d" + env "e" * t ^ kn) ^ kq * (env "d" + env "e" * t ^ kn) ^ kp =
        (env "d" + env "e" * t ^ kn) ^ (kp + kq) := by
      rw [show kp + kq = kq + kp by ring]
      apply Toolkit.zpow_mul_zpow_of
      by_cases hL0 : env "d" + env "e" * t ^ kn = 0
      · right
        constructor
        · by_contra hm; exact hL (by omega) hL0
        · by_contra hp; exact (hQLM (hQ (by omega))).1 hL0
      · exact Or.inl hL0
    rw [hfac t, mul_zpow (env "d" + env "e" * t ^ kn), ← hmerge]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #11: the trinomial factors as `(d + e x^n) (a / d + c x^n / e)`. -/
theorem rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.conditions
      rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.body
      rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.result rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, h0, ⟨k, hk⟩, he, hd⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2, hQ⟩ := hF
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

theorem rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_complex : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting, rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting, rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting, rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewriting, rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_03_03Version4_16Rule011BinomialPowerTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents
