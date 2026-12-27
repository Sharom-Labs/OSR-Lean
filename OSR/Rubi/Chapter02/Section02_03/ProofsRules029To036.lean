module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter02.Section02_03.Lemmas
public import OSR.Rubi.Chapter02.Section02_03.StatedRules001To035OfExpOfLinearOrBinomialInLinear
public import OSR.Rubi.Chapter02.Section02_03.StatedRules036To051OfExpOfLinearInLinearOrQuadratic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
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

/-- rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting with NeQ[d, 0] (numerically checked) -/
def rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.var "b")) (.pow (.var "d") (.int (-1)))))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9074
  description := "rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting with NeQ[d, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:32" "2 Exponentials/2.3 Miscellaneous exponentials.m#32"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction with NeQ[Multiply[f, Add[m, 1]], 0]; GtQ[F, 0] -/
def rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .gt (.var "F") (.int 0)]
  priority := 9354
  description := "rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction with NeQ[Multiply[f, Add[m, 1]], 0]; GtQ[F, 0]"
  provenance := Section02_03.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:26" "2 Exponentials/2.3 Miscellaneous exponentials.m#26"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) (hlnF : ∀ z : 𝕜, I.lt 0 z → I.lnDefined z) :
    ReductionHolds I "x" rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.conditions rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.body rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.result rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hFl : I.lnDefined (env "F") := by
    have h := hc (.gt (.var "F") (.int 0)) (by simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    exact hlnF _ (by simpa using h)
  have h2 : (2 : 𝕜) ≠ 0 := by
    intro h; have := hint 2 (by norm_num); push_cast at this; rw [h, norm_zero] at this; linarith
  have gm := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ek1 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have ek2 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hA := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hv0 : env "f" ≠ 0 := by tauto
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by rw [← h_m]; tauto
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.body →
      (env "e" + env "f" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ ∃ N : ℤ, I.toInt? (env "a" + env "b" * (env "c" + env "d" * w)⁻¹) = some N ∧ (N < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, Defined, eval, hk_m, hk0, Toolkit.toInt_neg_one] at h
    first | exact h | tauto
  obtain ⟨hu0, hc0, N0, hN0, hNF⟩ := hBody t hF.self_of_nhds
  rcases eq_or_ne (env "d") 0 with hd | hd0
  · have hNa : I.toInt? (env "a" + env "b" * (env "c")⁻¹) = some N0 := by simpa [hd] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      filter_upwards [hF] with w hw
      obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
      simp [Defined, eval, hk_m, em1, Toolkit.toInt_neg_one, Toolkit.toInt_two, h1, hc1, hN, hNF', hk1]
      first | done | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
      simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, em1, ek1, h1, hc1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto
    · simp only [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ1 := hΦ
      have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w := by
        funext w
        simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, em1, ek1, ek2, hd, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, eval, hk_m, em1, hd, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine (((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring
  · have hgd : HasDerivAt (fun w => env "a" + env "b" * (env "c" + env "d" * w)⁻¹)
        (env "b" * (-(env "d") / (env "c" + env "d" * t) ^ 2)) t := by
      have hl : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
      exact ((hl.inv hc0).const_mul _).const_add _
    have hev : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "a" + env "b" * (env "c" + env "d" * w)⁻¹ = n := by
      filter_upwards [hF] with w hw
      obtain ⟨-, -, N, hN, -⟩ := hBody w hw
      exact ⟨N, (I.toInt?_eq _ _).1 hN⟩
    have hb0 : env "b" = 0 := by
      have h0 := Toolkit.deriv_eq_zero_of_eventually_eq hgd (Toolkit.eventually_eq_of_eventually_int_of_norm hint hgd.continuousAt hev)
      simpa [hd0, hc0] using h0
    have hNa : I.toInt? (env "a") = some N0 := by simpa [hb0] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      filter_upwards [hF] with w hw
      obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
      simp [Defined, eval, hk_m, em1, Toolkit.toInt_neg_one, Toolkit.toInt_two, h1, hc1, hN, hNF', hk1]
      first | done | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
      simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, em1, ek1, h1, hc1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto
    · simp only [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ1 := hΦ
      have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w := by
        funext w
        simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, em1, ek1, ek2, hb0, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, eval, hk_m, em1, hb0, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine (((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring

theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_real_integer_exponents : rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.Holds .real :=
  rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Toolkit.one_le_norm_intCast_real (fun _ h => h)

theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_complex_integer_exponents : rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.Holds .complex :=
  rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Toolkit.one_le_norm_intCast_complex (fun _ h => by
    intro hz; rw [hz] at h; exact lt_irrefl _ h.2.2)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **2.3 #32** with `d ≠ 0`: when `b c = a d`, `(a + b x) / (c + d x) = b / d`. -/
theorem rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.conditions rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.body rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.result rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hcnd : env "b" * env "c" + -1 * env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hX : ∀ w, env "c" + env "d" * w ≠ 0 →
      env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹ = env "e" + env "f" * env "b" * (env "d")⁻¹ := by
    intro w hw
    have hC := mul_inv_cancel₀ hw
    have hdd := mul_inv_cancel₀ hd0
    generalize (env "c" + env "d" * w)⁻¹ = Ci at hC ⊢
    generalize (env "d")⁻¹ = di at hdd ⊢
    linear_combination env "f" * (-(Ci * di) * hcnd - (env "a" + env "b" * w) * Ci * hdd + env "b" * di * hC)
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, Defined, eval, hkm] at h
  have h0 := hF.self_of_nhds
  simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, Defined, eval, hkm, Toolkit.toInt_neg_one] at h0
  obtain ⟨-, hc0, N, hN, hNF⟩ := h0
  rw [hX t hc0] at hN
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.body →
      (k < 0 → env "g" + env "h" * w ≠ 0) := by
    intro w h
    simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, Defined, eval, hkm, Toolkit.toInt_neg_one] at h
    exact h.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, hkm]
    exact hD w hw
  · exact Eventually.of_forall fun w => by
      simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hd0]
      first | exact ⟨N, hN, hNF⟩ | (refine ⟨N, ?_, hNF⟩; simpa using hN)
  · simp only [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "g" + env "h" * t) ^ k) t := by
      convert hΦ using 1
      simp [eval, hkm]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.result) =
        fun w => env "F" ^ N * Φ "I1" w := by
      funext w
      simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      first | (left; rfl) | (left; simp) | (left; split <;> simp_all)
    rw [hfun]
    refine (hΦ'.const_mul _).congr_deriv ?_
    simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, eval, hkm, Toolkit.toInt_neg_one]
    rw [hX t hc0, hN]
    exact mul_comm _ _

theorem rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_real_integer_exponents : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.Holds .real :=
  rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_complex_integer_exponents : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.Holds .complex :=
  rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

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
/-- #32: `(a + b x) / (c + d x)` is constant when `b c = a d`. -/
theorem rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.conditions
      rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.body
      rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.result rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hr, hd⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have e1 (x : 𝕜) (h : c + d * x ≠ 0) :
      e + f * (a + b * x) * (c + d * x)⁻¹ = e + f * b * d⁻¹ := by
    have h2 : (a + b * x) * (c + d * x)⁻¹ = b * d⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h hd]
      linear_combination -hr
    rw [mul_assoc, h2, mul_assoc]
  have hC0 := ne t hC.self_of_nhds
  have hU0 := hU.self_of_nhds
  rw [e1 t hC0] at hU0 ⊢
  refine ⟨hX, fun Φ h1 => ⟨⟨Or.inl hd, hU0⟩, ?_⟩⟩
  exact (h1.const_mul _).congr_deriv (mul_comm _ _)

theorem rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_real : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_off_all_cuts : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_complex : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["e", "f"] (by decide) rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- #26: raising the exponent of `e + f x` beside `F^(a + b / (c + d x))`. -/
theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.conditions
      rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.body
      rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.result rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨hf, hm⟩, hF0⟩ := hcs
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
    ((((Toolkit.hasDerivAt_const_add_mul_variable c d t).inv hC0).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_real : rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section02_03.real_hasDerivAt_exponential_of_pos

theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_complex : rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section02_03.complex_hasDerivAt_exponential_of_pos

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #27: rewriting as the same integral. -/
theorem rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated.conditions
      rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated.body rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated.result
      rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated_holds_real : rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated.HoldsForAllExponents .real :=
  rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated_holds_complex : rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi23r25` with the condition `f ≠ 0`. -/
def rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate : CalculusRule :=
  { rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion with
    id := rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #25: splitting into two integrals. -/
theorem rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate.conditions
      rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate.body
        rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate.result
      rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate, rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∧ ¬e + f * x = 0 ∨ P.powDefined
    ((c + d * x) * (e + f * x)) (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hba0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  generalize P.pow F (a + b * (c + d * t)⁻¹) = W1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : d * e + -(c * f) = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_real : rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate.HoldsForAllExponents .real
  :=
  rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_off_all_cuts : rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion_holds_off_all_cuts : rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion.HoldsOffAllCuts .complex :=
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion, rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion_holds_real : rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion, rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting_holds_complex_integer_exponents : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate) rfl []
    (by simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting, rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate]) (by simp)
    rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting_holds_complex : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["e", "f"] (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate) rfl []
    (by simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting, rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate]) (by simp)
    rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting_holds_real : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate) rfl []
    (by simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting, rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate]) (by simp)
    rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting_holds_real_integer_exponents : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate) rfl []
    (by simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting, rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate]) (by simp)
    rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_real_integer_exponents
