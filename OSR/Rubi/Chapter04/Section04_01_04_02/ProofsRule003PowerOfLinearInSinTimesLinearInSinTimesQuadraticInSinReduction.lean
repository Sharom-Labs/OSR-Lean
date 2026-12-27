module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules001To014WithPowersOfLinearInSin
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules015To029WithPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules030To042WithPowersOfQuadraticInCosOrSin
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int 2))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1)))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)]
  priority := 12870
  description := "RUBI 4.1.4.2 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):3" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#3"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.conditions rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body
    rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))
    (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2))
    (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
  have hb : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hm1' : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hab : env "a" ^ 2 - env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2))
      (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hf,
        hm1'] at h ⊢
    tauto
  · simp only [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "b" * (env "m" + 1)) *
        ((((env "b" * env "B") + (((-1) * env "a") * env "C")) *
        ((env "b" * env "c") + (((-1) * env "a") * env "d"))) +
        ((((-1) * env "A") * env "b") * ((env "a" * env "c") + (((-1) * env "b") * env "d"))))) +
        ((((env "b" * env "B") *
        ((((env "a") ^ 2 * env "d") + (((env "b") ^ 2 * env "d") * (env "m" + 1))) +
        (((((-1) * env "a") * env "b") * env "c") * (env "m" + 2)))) +
        (((env "b" * env "c") + (((-1) * env "a") * env "d")) *
        (((env "A" * (env "b") ^ 2) * (env "m" + 2)) +
        (env "C" * ((env "a") ^ 2 + ((env "b") ^ 2 * (env "m" + 1))))))) *
        Real.sin ((env "e" + (env "f" * t))))) +
        (((((((-1) * env "b") * env "C") * env "d") * (env "m" + 1)) *
        ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))) *
        (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result) =
            fun w => ((((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
            (((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
            ((env "a") ^ 2 * env "C"))) * Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((((env "b") ^ 2 * env "f") * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            ((((-1) * 1) *
            ((((env "b") ^ 2 * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) *
            Φ "I1" w) := by
      funext w
      simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) *
        ((env "A" + (env "B" * Real.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Real.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hCd := (Real.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hm1'
    have hab' : env "a" ^ 2 + -env "b" ^ 2 ≠ 0 := by rwa [← sub_eq_add_neg]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (env "A"*env "a"*env "b"^3*env "d"*P*((m : ℤ) : ℝ) +
        env "A"*env "a"*env "b"^3*env "d"*P - env "A"*env "b"^4*env "c"*P*((m : ℤ) : ℝ) -
        env "A"*env "b"^4*env "c"*P - env "B"*env "a"^2*env "b"^2*env "d"*P*((m : ℤ) : ℝ) -
        env "B"*env "a"^2*env "b"^2*env "d"*P + env "B"*env "a"*env "b"^3*env "c"*P*((m : ℤ) : ℝ) +
        env "B"*env "a"*env "b"^3*env "c"*P + env "C"*env "a"^3*env "b"*env "d"*P*((m : ℤ) : ℝ) +
        env "C"*env "a"^3*env "b"*env "d"*P - env "C"*env "a"^2*env "b"^2*env "c"*P*((m : ℤ) : ℝ) -
        env "C"*env "a"^2*env "b"^2*env "c"*P) * hP

theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.conditions rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body
    rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))
    (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2))
    (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
  have hb : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hm1' : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hbfm
  have hab : env "a" ^ 2 - env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2))
      (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb, hf,
        hm1'] at h ⊢
    tauto
  · simp only [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "b" * (env "m" + 1)) *
        ((((env "b" * env "B") + (((-1) * env "a") * env "C")) *
        ((env "b" * env "c") + (((-1) * env "a") * env "d"))) +
        ((((-1) * env "A") * env "b") * ((env "a" * env "c") + (((-1) * env "b") * env "d"))))) +
        ((((env "b" * env "B") *
        ((((env "a") ^ 2 * env "d") + (((env "b") ^ 2 * env "d") * (env "m" + 1))) +
        (((((-1) * env "a") * env "b") * env "c") * (env "m" + 2)))) +
        (((env "b" * env "c") + (((-1) * env "a") * env "d")) *
        (((env "A" * (env "b") ^ 2) * (env "m" + 2)) +
        (env "C" * ((env "a") ^ 2 + ((env "b") ^ 2 * (env "m" + 1))))))) *
        Complex.sin ((env "e" + (env "f" * t))))) +
        (((((((-1) * env "b") * env "C") * env "d") * (env "m" + 1)) *
        ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))) *
        (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result) =
            fun w => ((((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
            (((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
            ((env "a") ^ 2 * env "C"))) * Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((((env "b") ^ 2 * env "f") * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            ((((-1) * 1) *
            ((((env "b") ^ 2 * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) *
            Φ "I1" w) := by
      funext w
      simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) *
        ((env "A" + (env "B" * Complex.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Complex.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hCd := (Complex.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hm1'
    have hab' : env "a" ^ 2 + -env "b" ^ 2 ≠ 0 := by rwa [← sub_eq_add_neg]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (env "A"*env "a"*env "b"^3*env "d"*P*((m : ℤ) : ℂ) +
        env "A"*env "a"*env "b"^3*env "d"*P - env "A"*env "b"^4*env "c"*P*((m : ℤ) : ℂ) -
        env "A"*env "b"^4*env "c"*P - env "B"*env "a"^2*env "b"^2*env "d"*P*((m : ℤ) : ℂ) -
        env "B"*env "a"^2*env "b"^2*env "d"*P + env "B"*env "a"*env "b"^3*env "c"*P*((m : ℤ) : ℂ) +
        env "B"*env "a"*env "b"^3*env "c"*P + env "C"*env "a"^3*env "b"*env "d"*P*((m : ℤ) : ℂ) +
        env "C"*env "a"^3*env "b"*env "d"*P - env "C"*env "a"^2*env "b"^2*env "c"*P*((m : ℤ) : ℂ) -
        env "C"*env "a"^2*env "b"^2*env "c"*P) * hP

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.4.2 #3: raising `m` by 1. -/
theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.conditions
      rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body
      rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10
  grind

theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_real : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_complex : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy_holds_complex_integer_exponents : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy, rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy_holds_complex : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy, rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy_holds_real : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy, rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy_holds_real_integer_exponents : rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy, rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_real_integer_exponents
