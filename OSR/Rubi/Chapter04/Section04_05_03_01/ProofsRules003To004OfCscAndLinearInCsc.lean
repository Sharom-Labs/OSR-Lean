module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules001To019WithPowersOfCsc
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules034To046WithPowersOfLinearInCsc
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules020To033OfLinearInCsc
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
    ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13700
  description := "RUBI 4.5.3.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):3" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#3"

/-- integration.rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "A", "B", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 13753
  description := "RUBI 4.5.3.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):4" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#4"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents : rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate.conditions rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate.body
    rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate.result rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧ env "a" + env "b" *
          (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0 := by
    intro w h
    simp [rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc] at h
    tauto
  obtain ⟨hs0, hq0⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, (hD w hw).1]
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc, (hD w hw).1, (hD w hw).2]
  · filter_upwards with w
    simp [rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((Real.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((Real.sin (env "e" + env "f" * t))⁻¹ *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate.result) =
        fun w => env "B" * (env "b")⁻¹ * Φ "I1" w +
          (env "A" * env "b" - env "a" * env "B") * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate.body =
        (Real.sin (env "e" + env "f" * t))⁻¹ *
            (env "A" + env "B" * (Real.sin (env "e" + env "f" * t))⁻¹) *
            (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹ := by
      simp [rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 hq0 ⊢
    rw [show env "a" + env "b" * S⁻¹ = (env "a" * S + env "b") / S by field_simp] at hq0 ⊢
    have hq1 : env "a" * S + env "b" ≠ 0 := by
      intro h0; apply hq0; rw [h0, zero_div]
    generalize hE : env "a" * S + env "b" = D at hq1 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate_holds_real_integer_exponents : rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate.conditions rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate.body
    rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate.result
  intro env hc t hF
  have hn0 : (env "A" * env "b") + (((-1) * env "a") * env "B") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0)) (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate])
  have hn0v : (env "A" * env "b") + (-env "a" * env "B") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0)) (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate])
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hr2 : ((env "a" * env "B") * env "m") + ((env "A" * env "b") * (env "m" + 1)) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate])
  have hn3_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (-env "B") * hza + (env "A") * hzb)
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (env "A") * hzb + (-env "B") * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, RealFunctions.csc] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one,
        RealFunctions.csc] at h hn0 hn3_0 hn3_1 hda hdb ⊢
    tauto
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w)
        rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate.result) =
            fun w => (((((-1) * env "B") *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m)) *
            ((env "f" * (env "m" + 1)))⁻¹) := by
      funext w
      simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, RealFunctions.csc, Real.cot_eq_cos_div_sin,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate.body =
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m)) *
        (env "A" + (env "B" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) := by
      simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hBm0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((hasDerivAt_const t (((-1) *
        env "B"))).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t (((env "f" * (env "m" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply]
    have hr2c : ((env "a" * env "B") * ((m : ℤ) : ℝ)) +
        ((env "A" * env "b") * (((m : ℤ) : ℝ) + 1)) - (0) = 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hr2
    have hn3_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero]
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hdb ?_
      linear_combination (env "B"*env "b") * hP + (0) * hr1 + (-S) * hr2c
    · have hdmm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
            1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = Pm
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hda ?_
      linear_combination (env "B"*env "a"^2*env "f"*Pm*S +
          env "B"*env "a"*env "b"*env "f"*Pm*((m : ℤ) : ℝ) + env "B"*env "a"*env "b"*env "f"*Pm) *
          hP + (-env "A"*env "f"*Pm*S^2*((m : ℤ) : ℝ) - env "A"*env "f"*Pm*S^2) * hr1 +
          (-env "a"*env "f"*Pm*S - env "b"*env "f"*Pm*S^2) * hr2c

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansion
  _root_.OSR.Rubi.rubi04_05_03_01Rule027PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm
  _root_.OSR.Rubi.rubi04_05_03_01Rule015CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule006CscTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule002TwoFactorsOfLinearInCscTimesCscPowerReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.3.1 #4: closed form. -/
theorem rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate.conditions
      rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate.body
      rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, he1, he2, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, ?_⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const
    _).neg).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz2
    clear hn1 hn2 hn3 hb20
    grind
  · field_simp
    subst hw1 hw2 hz2
    clear hn1 hn2 hn3 hb20
    grind

theorem rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate_holds_real : rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate_holds_complex : rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

section

open OSR OSR.Calculus OSR.FractionalPower

/-- The original tests already imply the nonzero written divisor. -/
theorem rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm_holds_real :
    rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm.HoldsForAllExponents .real := by
  refine CalculusRule.HoldsOffAllCuts.real_of_implied_conditions
    (r := rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm) (cs := rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate.conditions) ?_ ?_
  · intro env h c hc
    simp only [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact h _ (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm])
    · exact h _ (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm])
    · exact h _ (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm])
    · have hf := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm])
      have ha := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm])
      have hd := h (.ne (.var "B") (.int 0)) (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm])
      have he := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm])
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real] at hf ha hd he ⊢
      refine ⟨hf, fun hz => ?_⟩
      have hm : env "m" = -1 := by linear_combination hz
      rw [hm] at he
      simp at he
      exact he.elim ha hd
  · exact rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate_holds_real

/-- The original tests already imply the nonzero written divisor. -/
theorem rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm_holds_complex :
    rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm.HoldsForAllExponents .complex := by
  intro env h
  refine rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate_holds_complex env ?_
  intro c hc
  simp only [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact h _ (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm])
  · exact h _ (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm])
  · exact h _ (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm])
  · have hf := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm])
    have ha := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm])
    have hd := h (.ne (.var "B") (.int 0)) (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm])
    have he := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "m")) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm])
    norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex] at hf ha hd he ⊢
    refine ⟨hf, fun hz => ?_⟩
    have hm : env "m" = -1 := by linear_combination hz
    rw [hm] at he
    simp at he
    exact he.elim ha hd

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansion, rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate]) (by simp)
    rubi04_05_03_01Rule003CscTimesLinearInCscOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents
