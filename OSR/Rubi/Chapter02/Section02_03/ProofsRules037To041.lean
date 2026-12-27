module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter02.Section02_03.Lemmas
public import OSR.Rubi.Chapter02.Section02_03.StatedRules036To051OfExpOfLinearInLinearOrQuadratic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter02.Section02_03.StatedRules001To035OfExpOfLinearOrBinomialInLinear
import OSR.Rubi.Chapter02.Section02_03.StatedRules053To076WithPowersOfLinearInExp
import OSR.Rubi.Chapter02.Section02_03.StatedRules077To111AndUnreleasedRule090OfExpOfPowersOfLinearInLogAndGeneralForms
import OSR.Toolkit.Exponential
import OSR.Toolkit.IntegerLiterals -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.LocallyInteger
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi02_03Rule041ExpOfQuadraticRewriting with non-degeneracy conditions (numerically checked) -/
def rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:37"
  shape := .antiderivRec; x := "x"
  body := (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))) (.var "I1"))
  integrals := [("I1", (.pow (.var "F") (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))))]
  independent := ["F", "a", "b", "c"]
  conditions := [.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)]
  priority := 5500
  description := "RUBI 2.3 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:37" "2 Exponentials/2.3 Miscellaneous exponentials.m#37"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting with NeQ[d, 0] (numerically checked) -/
def rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "b") (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9088
  description := "rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting with NeQ[d, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:33" "2 Exponentials/2.3 Miscellaneous exponentials.m#33"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction with NeQ[Multiply[h, Add[m, 1]], 0]; GtQ[F, 0] -/
def rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .gt (.var "F") (.int 0)]
  priority := 9355
  description := "rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction with NeQ[Multiply[h, Add[m, 1]], 0]; GtQ[F, 0]"
  provenance := Section02_03.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:35" "2 Exponentials/2.3 Miscellaneous exponentials.m#35"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) (hlnF : ∀ z : 𝕜, I.lt 0 z → I.lnDefined z) :
    ReductionHolds I "x" rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.conditions rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.body rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.result rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hFl : I.lnDefined (env "F") := by
    have h := hc (.gt (.var "F") (.int 0)) (by simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    exact hlnF _ (by simpa using h)
  have h2 : (2 : 𝕜) ≠ 0 := by
    intro h; have := hint 2 (by norm_num); push_cast at this; rw [h, norm_zero] at this; linarith
  have gm := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ek1 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have ek2 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hA := hc (.ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hv0 : env "h" ≠ 0 := by tauto
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by rw [← h_m]; tauto
  have hbc : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    intro h0; apply h; linear_combination h0
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.body →
      (env "g" + env "h" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ ∃ N : ℤ, I.toInt? (env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) = some N ∧ (N < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, Defined, eval, hk_m, hk0, Toolkit.toInt_neg_one] at h
    first | exact h | tauto
  obtain ⟨hu0, hc0, N0, hN0, hNF⟩ := hBody t hF.self_of_nhds
  have hgd : HasDerivAt (fun w => env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹)
      (env "f" * (env "b" * env "c" - env "a" * env "d") / (env "c" + env "d" * t) ^ 2) t := by
    have hl : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    have hab : HasDerivAt (fun w => env "a" + env "b" * w) (env "b") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
    refine (((hab.const_mul (env "f")).mul (hl.inv hc0)).const_add (env "e")).congr_deriv ?_
    simp only [Pi.inv_apply]
    field_simp
    ring
  have hev : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹ = n := by
    filter_upwards [hF] with w hw
    obtain ⟨-, -, N, hN, -⟩ := hBody w hw
    exact ⟨N, (I.toInt?_eq _ _).1 hN⟩
  have hf0 : env "f" = 0 := by
    have h0 := Toolkit.deriv_eq_zero_of_eventually_eq hgd (Toolkit.eventually_eq_of_eventually_int_of_norm hint hgd.continuousAt hev)
    simpa [hbc, hc0] using h0
  have hNa : I.toInt? (env "e") = some N0 := by simpa [hf0] using hN0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
    simp [Defined, eval, hk_m, em1, Toolkit.toInt_neg_one, Toolkit.toInt_two, h1, hc1, hN, hNF', hk1]
    first | done | tauto
  · filter_upwards [hF] with w hw
    obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
    simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, em1, ek1, h1, hc1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
    first | done | tauto
  · simp only [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.result) =
        fun w => (env "g" + env "h" * w) ^ (k + 1) * env "F" ^ N0 * (env "h" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w := by
      funext w
      simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, em1, ek1, ek2, hf0, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | (field_simp; done) | (field_simp; ring1)
    have hEF : eval I (Function.update env "x" t) rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.body = (env "g" + env "h" * t) ^ k * env "F" ^ N0 := by
      simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, eval, hk_m, em1, hf0, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    rw [hfun, hEF]
    have hl : HasDerivAt (fun w => (env "g" + env "h" * w)) (env "h") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "h")).const_add (env "g")
    have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
    refine (((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    push_cast
    field_simp
    ring

theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_real_integer_exponents : rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.Holds .real :=
  rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Toolkit.one_le_norm_intCast_real (fun _ h => h)

theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_complex_integer_exponents : rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.Holds .complex :=
  rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Toolkit.one_le_norm_intCast_complex (fun _ h => by
    intro hz; rw [hz] at h; exact lt_irrefl _ h.2.2)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **2.3 #33** with `d ≠ 0`: `e + f (a + b x)/(c + d x) = (d e + b f)/d - f (b c - a d)/(d (c + d x))`. -/
theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.conditions rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.body rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.result rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hX : ∀ w, env "c" + env "d" * w ≠ 0 →
      (env "d" * env "e" + env "b" * env "f") * (env "d")⁻¹ +
          -1 * env "f" * (env "b" * env "c" + -1 * env "a" * env "d") * (env "d" * (env "c" + env "d" * w))⁻¹ =
        env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹ := by
    intro w hw
    rw [mul_inv]
    have hC := mul_inv_cancel₀ hw
    have hdd := mul_inv_cancel₀ hd0
    generalize (env "c" + env "d" * w)⁻¹ = Ci at hC ⊢
    generalize (env "d")⁻¹ = di at hdd ⊢
    linear_combination env "e" * hdd + env "f" * (-(env "b" * di) * hC + (env "a" + env "b" * w) * Ci * hdd)
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, Defined, eval, hkm] at h
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.body →
      (k < 0 → env "g" + env "h" * w ≠ 0) ∧ env "c" + env "d" * w ≠ 0 ∧
        ∃ n, I.toInt? (env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) = some n ∧
          (n < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, Defined, eval, hkm, Toolkit.toInt_neg_one] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, N, hN, hNF⟩ := hD w hw
    rw [← hX w h2] at hN
    simp [Defined, eval, hkm, Toolkit.toInt_neg_one, hd0, h2]
    first | exact ⟨h1, N, hN, hNF⟩ | (refine ⟨h1, N, ?_, hNF⟩; simpa using hN)
  · exact Eventually.of_forall fun w => by simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, eval, hkm, Toolkit.toInt_neg_one]
    have key : (env "d" * env "e" + env "b" * env "f") * (env "d")⁻¹ +
        -(env "f" * (env "b" * env "c" + -(env "a" * env "d")) * ((env "c" + env "d" * t)⁻¹ * (env "d")⁻¹)) =
        env "e" + env "f" * (env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹ := by
      have h := hX t ht.2.1
      rw [mul_inv] at h
      linear_combination h
    left
    rw [key]

theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_real_integer_exponents : rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.Holds .real :=
  rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_complex_integer_exponents : rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.Holds .complex :=
  rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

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
/-- #33: `(a + b x) / (c + d x) = b / d - (b c - a d) / (d (c + d x))`. -/
theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.conditions
      rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.body
      rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.result rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, hd⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have e1 (x : 𝕜) (h : c + d * x ≠ 0) : e + f * (a + b * x) * (c + d * x)⁻¹ =
      (d * e + b * f) * d⁻¹ + -(f * (b * c + -(a * d)) * (d * (c + d * x))⁻¹) := by
    generalize hz : c + d * x = z at *
    field_simp
    subst hz
    ring
  refine ⟨⟨hX, ⟨Or.inl hd, hC.mono fun x h => Or.inl ⟨hd, ne x h⟩⟩,
    (hC.and hU).mono fun x h => e1 x (ne x h.1) ▸ h.2⟩, fun Φ h1 => ?_⟩
  rw [e1 t (ne t hC.self_of_nhds)]
  exact h1

theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_real : rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_off_all_cuts : rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_complex : rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["e", "f"] (by decide) rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- #35: raising the exponent of `g + h x` beside `F^(e + f (a + b x) / (c + d x))`. -/
theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.conditions
      rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.body
      rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.result rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, ⟨hf, hm⟩, hF0⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have hC0 := ne t hC.self_of_nhds
  refine ⟨⟨⟨hXi, hC, hU⟩, hC.mono fun x h => Or.inl (pow_ne_zero 2 (ne x h))⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl ⟨hf, hm⟩⟩, hL, Or.inl ⟨hf, hm⟩⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).mul (Toolkit.hasDerivAt_const_base_pow_comp hD
    ((((Toolkit.hasDerivAt_const_add_mul_variable a b t).const_mul f).mul
      ((Toolkit.hasDerivAt_const_add_mul_variable c d t).inv hC0)).const_add e))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [K.pow_add_one m hX0]
  generalize P.pow F _ = U
  generalize P.pow (g + h * t) m = V
  generalize g + h * t = z at hX0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  field_simp
  subst hw
  ring

theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_real : rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section02_03.real_hasDerivAt_exponential_of_pos

theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_complex : rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["e", "f"] (by decide) <|
  rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section02_03.complex_hasDerivAt_exponential_of_pos

/-- #37: completing the square in `F^(a + b x + c x^2)`. -/
theorem rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (rigid : ∀ (F : 𝕜) (q : 𝕜 → 𝕜) (t : 𝕜), ContinuousAt q t →
      (∀ᶠ v in 𝓝 t, P.powDefined F (q v)) →
        (I.lnDefined F ∧ ∀ p, P.powDefined F p) ∨ ∀ᶠ v in 𝓝 t, q v = q t)
    (laws : ∀ F : 𝕜, (I.lnDefined F → F ≠ 0 ∧ (∀ p, P.pow F p ≠ 0) ∧
      (∀ (s : 𝕜) (k : ℤ), P.pow F (s * k) = P.pow F s ^ k) ∧
      ∀ G, I.lnDefined G → ∀ p q r, q * I.ln G = r * I.ln F →
        P.pow G (p + q) = P.pow G p * P.pow F r) ∧
      ∀ p, P.powDefined F p → P.powDefined F (-p)) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate.conditions
      rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate.body
      rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate.result rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hL, hp⟩ := (rigid F (fun v => a + b * v + c * v ^ 2) t (by fun_prop) hF).resolve_right
    fun h => hcs (Toolkit.leading_coefficient_eq_zero_of_eventually_const h)
  refine ⟨⟨Or.inl hcs, Eventually.of_forall fun x => hp _⟩, fun Φ h1 =>
    ⟨⟨Or.inl hcs, hp _⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [← ((laws F).1 hL).2.2.2 F hL _ _ _ rfl]
  congr 1
  field_simp
  ring

theorem rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_real : rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section02_03.real_powDefined_forall_or_exponent_eventually_constant Section02_03.real_exponential_base_laws

theorem rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_off_all_cuts : rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section02_03.complex_powDefined_forall_or_exponent_eventually_constant
    Section02_03.complex_exponential_base_laws

theorem rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_complex : rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b", "c"] (by decide) rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi23r34` with the condition `h ≠ 0`. -/
def rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate : CalculusRule :=
  { rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion with
    id := rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0)] ++ [.ne (.var "h") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #34: splitting into two integrals. -/
theorem rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate.conditions
      rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate.body
        rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate.result
      rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate, rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∧ ¬g + h * x = 0 ∨ P.powDefined
    ((c + d * x) * (g + h * x)) (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hba0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  generalize P.pow F (e + f * (a + b * t) * (c + d * t)⁻¹) = W1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : g + h * t = z3 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : d * g + -(c * h) = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3
  grind

theorem rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_real : rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate.HoldsForAllExponents .real
  :=
  rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_off_all_cuts : rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_complex : rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate.HoldsForAllExponents
  .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["e", "f"] (by decide) rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting_holds_complex : rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["e", "f"] (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate) rfl []
    (by simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting, rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate]) (by simp)
    rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting_holds_real : rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate) rfl []
    (by simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting, rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate]) (by simp)
    rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion_holds_complex : rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["e", "f"] (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion, rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion_holds_real : rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion, rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi02_03Rule041ExpOfQuadraticRewriting_holds_complex : rubi02_03Rule041ExpOfQuadraticRewriting.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b", "c"] (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi02_03Rule041ExpOfQuadraticRewriting, rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "c") (.int 0)) (by simp [rubi02_03Rule041ExpOfQuadraticRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi02_03Rule041ExpOfQuadraticRewriting_holds_real : rubi02_03Rule041ExpOfQuadraticRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi02_03Rule041ExpOfQuadraticRewriting, rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "c") (.int 0)) (by simp [rubi02_03Rule041ExpOfQuadraticRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_real.off_all_cuts_real
