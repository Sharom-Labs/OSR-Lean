module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.Lemmas
public import OSR.Rubi.Chapter02.Section02_03.StatedRules001To035OfExpOfLinearOrBinomialInLinear
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Rubi.Chapter02.Section02_03.StatedRules036To051OfExpOfLinearInLinearOrQuadratic
import OSR.Rubi.Chapter02.Section02_03.StatedRules053To076WithPowersOfLinearInExp
import OSR.Rubi.Chapter02.Section02_03.StatedRules077To111AndUnreleasedRule090OfExpOfPowersOfLinearInLogAndGeneralForms
import OSR.Toolkit.Exponential
import OSR.Toolkit.IntegerLiterals -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.LocallyInteger
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy with NeQ[Multiply[Add[m, 1], Power[f, 2]], 0]; NeQ[Multiply[Power[f, 2], Add[m, 1]], 0]; GtQ[F, 0] -/
def rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "f") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.var "d") (.int 2))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "f") (.int 2))) (.int 0),
    .ne (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .gt (.var "F") (.int 0)]
  priority := 9352
  description := "rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy with NeQ[Multiply[Add[m, 1], Power[f, 2]], 0]; NeQ[Multiply[Power[f, 2], Add[m, 1]], 0]; GtQ[F, 0]"
  provenance := Section02_03.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:23" "2 Exponentials/2.3 Miscellaneous exponentials.m#23"

/-- rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy with NeQ[Multiply[f, Add[m, 1]], 0]; GtQ[F, 0] -/
def rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 2),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .gt (.var "F") (.int 0)]
  priority := 9353
  description := "rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy with NeQ[Multiply[f, Add[m, 1]], 0]; GtQ[F, 0]"
  provenance := Section02_03.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:24" "2 Exponentials/2.3 Miscellaneous exponentials.m#24"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) (hlnF : ∀ z : 𝕜, I.lt 0 z → I.lnDefined z) :
    ReductionHolds I "x" rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.conditions rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.body rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.result rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hFl : I.lnDefined (env "F") := by
    have h := hc (.gt (.var "F") (.int 0)) (by simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    exact hlnF _ (by simpa using h)
  have h2 : (2 : 𝕜) ≠ 0 := by
    intro h; have := hint 2 (by norm_num); push_cast at this; rw [h, norm_zero] at this; linarith
  have gm := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ek1 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have ek2 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hA := hc (.ne (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "f") (.int 2))) (.int 0)) (by simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hv0 : env "f" ≠ 0 := by tauto
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by rw [← h_m]; tauto
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.body →
      (env "e" + env "f" * w) ≠ 0 ∧ ∃ N : ℤ, I.toInt? (env "a" + env "b" * (env "c" + env "d" * w) ^ 2) = some N ∧ (N < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, Defined, eval, hk_m, hk0, Toolkit.toInt_two] at h
    first | exact h | tauto
  obtain ⟨hu0, N0, hN0, hNF⟩ := hBody t hF.self_of_nhds
  rcases eq_or_ne (env "d") 0 with hd | hd0
  · have hNa : I.toInt? (env "a" + env "b" * env "c" ^ 2) = some N0 := by simpa [hd] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      · obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
        simp [Defined, eval, hk_m, em1, em2, Toolkit.toInt_two, h1, hN, hNF', hk1]
        first | done | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, em1, ek1, Toolkit.toInt_two, h1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto
    · simp only [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
      obtain ⟨hΦ1, hΦ2⟩ := hΦ
      have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w + 0 * Φ "I2" w := by
        funext w
        simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_m, em1, em2, Toolkit.toInt_two, ek1, ek2, hd, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, eval, hk_m, em1, em2, Toolkit.toInt_two, hd, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine ((((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).add (hΦ2.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring
  · have hev : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "a" + env "b" * (env "c" + env "d" * w) ^ 2 = n := by
      filter_upwards [hF] with w hw
      obtain ⟨-, N, hN, -⟩ := hBody w hw
      exact ⟨N, (I.toInt?_eq _ _).1 hN⟩
    have hdz := Toolkit.eventually_deriv_eq_zero_of_eventually_int hint (g := fun w => env "a" + env "b" * (env "c" + env "d" * w) ^ 2)
      (g' := fun w => env "b" * ((2 : ℕ) * (env "c" + env "d" * w) ^ (2 - 1) * env "d"))
      (Eventually.of_forall fun w => by
        have hl : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") w := by
          simpa using ((hasDerivAt_id w).const_mul (env "d")).const_add (env "c")
        exact (hl.pow 2).const_mul _ |>.const_add _) hev
    have hb0 : env "b" = 0 := by
      obtain ⟨w, hwt, hw⟩ := Toolkit.exists_ne_of_eventually hdz
      have ht := hdz.self_of_nhds
      by_contra hb
      have key : ∀ z, env "c" + env "d" * z = 0 → env "c" + env "d" * z = 0 := by
        intro z hz
        exact hz
      have e1 := key t (by simpa [hb, hd0, h2] using ht)
      have e2 := key w (by simpa [hb, hd0, h2] using hw)
      apply hwt
      have : env "d" * (w - t) = 0 := by linear_combination e2 - e1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hd0
      · exact sub_eq_zero.1 h
    have hNa : I.toInt? (env "a") = some N0 := by simpa [hb0] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      · obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
        simp [Defined, eval, hk_m, em1, em2, Toolkit.toInt_two, h1, hN, hNF', hk1]
        first | done | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, em1, ek1, Toolkit.toInt_two, h1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto
    · simp only [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
      obtain ⟨hΦ1, hΦ2⟩ := hΦ
      have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w + 0 * Φ "I2" w := by
        funext w
        simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_m, em1, em2, Toolkit.toInt_two, ek1, ek2, hb0, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, eval, hk_m, em1, em2, Toolkit.toInt_two, hb0, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine ((((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).add (hΦ2.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) (hlnF : ∀ z : 𝕜, I.lt 0 z → I.lnDefined z) :
    ReductionHolds I "x" rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.conditions rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.body rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.result rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hFl : I.lnDefined (env "F") := by
    have h := hc (.gt (.var "F") (.int 0)) (by simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    exact hlnF _ (by simpa using h)
  have h2 : (2 : 𝕜) ≠ 0 := by
    intro h; have := hint 2 (by norm_num); push_cast at this; rw [h, norm_zero] at this; linarith
  have gm := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ek1 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have ek2 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hA := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hv0 : env "f" ≠ 0 := by tauto
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by rw [← h_m]; tauto
  have gn := hc (.gt (.var "n") (.int 2)) (by simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hj : 2 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by simpa using gn)
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hjne : j - 1 ≠ 0 := by omega
  have hjk : (j : 𝕜) ≠ 0 := by
    intro h; have := hint j (by omega); rw [h, norm_zero] at this; linarith
  have en1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have en1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.body →
      (env "e" + env "f" * w) ≠ 0 ∧ ∃ N : ℤ, I.toInt? (env "a" + env "b" * (env "c" + env "d" * w) ^ j) = some N ∧ (N < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, Defined, eval, hk_m, hk0, hk_n, hj0] at h
    first | exact h | tauto
  obtain ⟨hu0, N0, hN0, hNF⟩ := hBody t hF.self_of_nhds
  rcases eq_or_ne (env "d") 0 with hd | hd0
  · have hNa : I.toInt? (env "a" + env "b" * env "c" ^ j) = some N0 := by simpa [hd] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_n, em1, en1, en1', hj1, h1, hN, hNF', hk1]
      first | done | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_n, em1, ek1, h1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto
    · simp only [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ1 := hΦ
      have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w := by
        funext w
        simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_n, em1, en1, en1', ek1, ek2, hd, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, eval, hk_m, hk_n, em1, en1, en1', hd, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine (((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring
  · have hev : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "a" + env "b" * (env "c" + env "d" * w) ^ j = n := by
      filter_upwards [hF] with w hw
      obtain ⟨-, N, hN, -⟩ := hBody w hw
      exact ⟨N, (I.toInt?_eq _ _).1 hN⟩
    have hdz := Toolkit.eventually_deriv_eq_zero_of_eventually_int hint (g := fun w => env "a" + env "b" * (env "c" + env "d" * w) ^ j)
      (g' := fun w => env "b" * ((j : 𝕜) * (env "c" + env "d" * w) ^ (j - 1) * env "d"))
      (Eventually.of_forall fun w => by
        have hl : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") w := by
          simpa using ((hasDerivAt_id w).const_mul (env "d")).const_add (env "c")
        exact ((hasDerivAt_zpow j _ (Or.inr (by omega))).comp w hl).const_mul _ |>.const_add _) hev
    have hb0 : env "b" = 0 := by
      obtain ⟨w, hwt, hw⟩ := Toolkit.exists_ne_of_eventually hdz
      have ht := hdz.self_of_nhds
      by_contra hb
      have key : ∀ z, env "c" + env "d" * z = 0 → env "c" + env "d" * z = 0 := by
        intro z hz
        exact hz
      have e1 := key t (by simpa [hb, hd0, hjk, zpow_eq_zero_iff hjne] using ht)
      have e2 := key w (by simpa [hb, hd0, hjk, zpow_eq_zero_iff hjne] using hw)
      apply hwt
      have : env "d" * (w - t) = 0 := by linear_combination e2 - e1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hd0
      · exact sub_eq_zero.1 h
    have hNa : I.toInt? (env "a") = some N0 := by simpa [hb0] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_n, em1, en1, en1', hj1, h1, hN, hNF', hk1]
      first | done | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_n, em1, ek1, h1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto
    · simp only [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ1 := hΦ
      have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w := by
        funext w
        simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_n, em1, en1, en1', ek1, ek2, hb0, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, eval, hk_m, hk_n, em1, en1, en1', hb0, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine (((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_real_integer_exponents : rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.Holds .real :=
  rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Toolkit.one_le_norm_intCast_real (fun _ h => h)

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.Holds .complex :=
  rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Toolkit.one_le_norm_intCast_complex (fun _ h => by
    intro hz; rw [hz] at h; exact lt_irrefl _ h.2.2)

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_real_integer_exponents : rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.Holds .real :=
  rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Toolkit.one_le_norm_intCast_real (fun _ h => h)

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.Holds .complex :=
  rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Toolkit.one_le_norm_intCast_complex (fun _ h => by
    intro hz; rw [hz] at h; exact lt_irrefl _ h.2.2)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting _root_.OSR.Rubi.rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting
  _root_.OSR.Rubi.rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy
  _root_.OSR.Rubi.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy _root_.OSR.Rubi.rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy _root_.OSR.Rubi.rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction
  _root_.OSR.Rubi.rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction _root_.OSR.Rubi.rubi02_03Rule041ExpOfQuadraticRewriting _root_.OSR.Rubi.rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewriting
  _root_.OSR.Rubi.rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #23: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^2)`. -/
theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.conditions
      rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.body
      rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.result rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, ⟨hm, hf⟩, -, hF0⟩ := hcs
  obtain ⟨hX, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hf0 : f ≠ 0 := fun h => hf (by rw [h]; ring)
  refine ⟨⟨⟨hXi, hU⟩, hX.mono fun x h => K.defined_add_two h, hU⟩, fun Φ h1 h2 =>
    ⟨⟨⟨⟨hXi, hU⟩, Or.inl ⟨hm, hf⟩⟩, hL, Or.inl ⟨hf, hm⟩⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).const_mul f).mul (Toolkit.hasDerivAt_const_base_pow_comp hD
    (((Toolkit.hasDerivAt_linear_sq c d t).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _)).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_two m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize hz : e + f * t = z at hX0 ⊢
  field_simp
  subst hz
  push_cast
  ring

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_real : rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section02_03.real_hasDerivAt_exponential_of_pos

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_off_all_cuts : rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section02_03.complex_hasDerivAt_exponential_of_pos

omit [CharZero 𝕜] in
/-- #24: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^n)`. -/
theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.conditions
      rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.body
      rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.result rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, -, ⟨hf, hm⟩, hF0⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hC.mono fun x h => K.defined_add_neg_one h⟩, hC, hU⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl ⟨hf, hm⟩⟩, hL, Or.inl ⟨hf, hm⟩⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).mul (Toolkit.hasDerivAt_const_base_pow_comp hD
    (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_neg_one n hC0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize P.pow (c + d * t) n = W
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_real : rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section02_03.real_hasDerivAt_exponential_of_pos

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_complex : rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section02_03.complex_hasDerivAt_exponential_of_pos

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.conditions rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.body rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.result rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, -, Ho1, Ho2, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := e + f * x) (e := m + -1 * 1) (r := P.pow (e + f * x) m * (e + f
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := m + -1 * 1 + -1) (r := P.pow (e + f * x) m * ((e + f
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := m + -1 * 2) (r := P.pow (e + f * x) m * ((e + f
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : b * d ^ 2 ≠ 0 := by
    rw [show b * d ^ 2 = b * d ^ 2 by ring]
    exact mul_ne_zero (H3) (pow_ne_zero _ H4)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a + b * c ^ 2) (2 * b * c * d) (b * d ^ 2) x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr hn1)
  have hn2 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H5))
  have hn3 : 2 * b * d ^ 2 * I.ln F ≠ 0 := by
    rw [show 2 * b * d ^ 2 * I.ln F = 2 * b * I.ln F * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn2)) (pow_ne_zero _ H4)
  refine ⟨⟨⟨hp1.1, H7⟩, hp3.1, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, hb1, hn3⟩, H4⟩, hb1, hn3⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ?_⟩
  have hx1 : e + f * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (e + f * x) m = X1 at *
  generalize P.pow F (a + b * (c + d * x) ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : e + f * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_real : rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.HoldsForAllExponents .real := rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_off_all_cuts : rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.HoldsOffAllCuts .complex := rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_of_laws InterpretationLaws.complex
    (.complex .none)

end

end OSR.Rubi
