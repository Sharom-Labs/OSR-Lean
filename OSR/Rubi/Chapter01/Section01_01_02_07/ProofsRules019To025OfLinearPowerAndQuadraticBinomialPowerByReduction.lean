module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules017To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02 with the non-degeneracy conditions of its result -/
def rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))]
  independent := ["a", "c", "d", "e", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .gt (.int 0) (.var "m"), .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0), .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)]
  priority := 9191
  description := "rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02 with the non-degeneracy conditions of its result"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:46" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#46"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.conditions rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.body rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.result rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate, Defined, eval, hk_m, hk_p, Toolkit.toInt_two] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have em1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em3 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.body → (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate, Defined, eval, hk_m, hk_p, Toolkit.toInt_two] at h
    first | exact h | exact ⟨h.1, h.2⟩ | tauto
  have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  have hQd : HasDerivAt (fun w => (env "a" + env "c" * w ^ 2)) (env "c" * (2 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (env "c")).const_add (env "a")
    convert this using 1
    norm_num
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at heq
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hA1 := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate])
  simp [Condition.Holds, Defined, eval] at hA1
  have hc0 : env "c" ≠ 0 := by intro h; simp [h] at hA0
  have hd0 : env "d" ≠ 0 := by intro h; simp [h] at hA0
  have hmp : env "m" + env "p" + 1 ≠ 0 := by intro h; simp [h] at hA0
  have ha0 : env "a" ≠ 0 := by intro h; simp [h, hc0, hd0] at heq
  have he0 : env "e" ≠ 0 := by intro h; simp [h, hc0, hd0] at heq
  have gm := hc (.gt (.int 0) (.var "m")) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate])
  have hk : k < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk1 : k + 1 < 0 ∨ ¬ k + 1 < 0 := em _
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hD, hQ⟩ := hBody w hw
    simp [Defined, eval, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    exact ⟨fun _ => hD hk, hQ⟩
  · filter_upwards [hF] with w hw
    obtain ⟨hD, hQ⟩ := hBody w hw
    simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two, hA0, hA1]
    exact ⟨fun _ => hD hk, fun h => hQ (by omega)⟩
  · simp only [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hD0', hQ0'⟩ := hBody t hF.self_of_nhds
    have hD0 : (env "d" + env "e" * t) ≠ 0 := hD0' hk
    have hQq : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (hQ0' h)
      · exact Or.inr (by omega)
    have hQq1 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      rcases hQq with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k + 1) * (env "a" + env "c" * t ^ 2) ^ q) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.body = (env "d" + env "e" * t) ^ k * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate, eval, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.result) =
        fun w => -1 * env "e" * (env "d" + env "e" * w) ^ k * (env "a" + env "c" * w ^ 2) ^ (q + 1) * (2 * env "c" * env "d" * (env "m" + env "p" + 1))⁻¹ +
          (env "m" + 2 * env "p" + 2) * (2 * env "d" * (env "m" + env "p" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_p, em1, em1', em2, em2', em3, ep1, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hDp := HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inl hD0)) hDd
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hQq1) hQd
    refine ((((hDp.const_mul (-1 * env "e")).mul hQp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hQq, show (env "d" + env "e" * t) ^ (k + 1) = (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) * (env "d" + env "e" * t) by
      rw [zpow_add_one₀ hD0, ← zpow_add_one₀ hD0 (k - 1), sub_add_cancel],
      show (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) by rw [← zpow_add_one₀ hD0, sub_add_cancel]]
    generalize (env "d" + env "e" * t) ^ (k - 1) = Dk
    generalize (env "a" + env "c" * t ^ 2) ^ q = Qp
    have ha : env "a" = -(env "c" * env "d" ^ 2) / env "e" ^ 2 := by
      field_simp; linear_combination heq
    rw [ha]
    rw [h_m, h_p] at *
    field_simp
    push_cast
    ring

theorem rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate_holds_real_integer_exponents : rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.Holds .real := rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate_holds_complex_integer_exponents : rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate.Holds .complex := rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02_holds_complex_integer_exponents : rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02, rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h1 := h (.gt (.int 0) (.var "m")) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02_holds_real_integer_exponents : rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02, rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h1 := h (.gt (.int 0) (.var "m")) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02Nondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, Hg1, H1, ⟨k1, hi1⟩, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) ((k1 : 𝕜) / 2) * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + -1 * 1 + -1) (r := P.pow (c + d * x) n * ((c + d
      * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H5) (H1)⟩, H1⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : n + 2 * ((k1 : 𝕜) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule019LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k2 : 𝕜)) (r := (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : c ^ (k2 - 1) = c ^ k2
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k2) H1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k2 : 𝕜) + -1 * 1) (r := c ^ k2 * c⁻¹) (k2 - 1) (H1)
      (by push_cast; ring) (hz1)
  have hz2 : (a + b * x ^ 2) ^ (k1 + 1) = (a + b * x ^ 2) ^ k1 * (a + b
      * x ^ 2) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 1 (by ring)
          (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2) (e := (k1 : 𝕜) + 1) (r := (a + b * x ^ 2) ^ k1
      * (a + b * x ^ 2)) (k1 + 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz2)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2) (e := (k1 : 𝕜) + 1 + -1) (r := (a + b
      * x ^ 2) ^ k1) k1 ((L.pow.ne_zero _ _ H6))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp5.2]
  have hn1 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn2 : 2 * b * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show 2 * b * ((k1 : 𝕜) + 1) = 2 * b * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨⟨⟨hp1.1, hp3.1⟩, hp2.1⟩, ⟨⟨hp3.1, hp4.1⟩, hn2⟩, ?_⟩
  have hn3 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize (c + d * x) ^ k2 = X1 at *
  generalize (a + b * x ^ 2) ^ k1 = X2 at *
  generalize c ^ k2 = X3 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule025LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
