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
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 13012
  description := "RUBI 4.1.4.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):1" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#1"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.conditions rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body
    rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hrel : env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) ∧
          (k < 0 → env "c" + env "d" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, hkn] at h ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m +
        1) * (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
        (env "b" * env "B" - env "a" * env "C" + env "b" * env "C" *
        Real.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, hkn, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result) = fun w => (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
            (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
            (env "A" + env "B" * Real.sin (env "e" + env "f" * t) + env "C" *
            (Real.sin (env "e" + env "f" * t)) ^ 2) := by
      simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ1'.const_mul _).congr_deriv ?_
    obtain ⟨hA0, -⟩ := hD t hF.self_of_nhds
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hA0 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hA : env "A" = (env "a" * env "b" * env "B" - env "a" ^ 2 * env "C") / env "b" ^ 2 := by
      field_simp
      linear_combination hrel
    rw [eA, hA]
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k = Q
    generalize Real.sin (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.conditions rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body
    rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hrel : env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkn] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) ∧
          (k < 0 → env "c" + env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkn, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1, hkn] at h ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb]
  · simp only [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m + 1) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
        (env "b" * env "B" - env "a" * env "C" + env "b" * env "C" *
        Complex.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, hkn, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result) = fun w => (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
            (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
            (env "A" + env "B" * Complex.sin (env "e" + env "f" * t) + env "C" *
            (Complex.sin (env "e" + env "f" * t)) ^ 2) := by
      simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, eval, FieldInterpretation.complex, hkm, hkn, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ1'.const_mul _).congr_deriv ?_
    obtain ⟨hA0, -⟩ := hD t hF.self_of_nhds
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hA0 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hA : env "A" = (env "a" * env "b" * env "B" - env "a" ^ 2 * env "C") / env "b" ^ 2 := by
      field_simp
      linear_combination hrel
    rw [eA, hA]
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    generalize (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k = Q
    generalize Complex.sin (env "e" + env "f" * t) = Y
    field_simp
    ring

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

/-- 4.1.4.2 #1: raising `m` by 1. -/
theorem rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.conditions
      rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body
      rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hg1 hb10 hb20
  grind

theorem rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_real : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_off_all_cuts : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_complex : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting_holds_complex_integer_exponents : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting, rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting_holds_complex : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting, rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting_holds_real : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting, rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting_holds_real_integer_exponents : rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting, rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_real_integer_exponents
