module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_04_01.StatedRules001To015
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "a") (.app2 .add (.var "A") (.app2 .mul (.int (-1)) (.var "C"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "B", "C", "m"]
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 13146
  description := "RUBI 4.3.4.1 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):12" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#12"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.conditions rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body
    rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : ((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
      ((env "a") ^ 2 * env "C") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hn2 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hn3_0 : env "b" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hn2, hn3_0,
        hn3_1, hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        (((env "b" * env "B") + (env "a" * (env "A" + ((-1) * env "C")))) +
        (((-1) *
        (((env "A" * env "b") + (((-1) * env "a") * env "B")) + (((-1) * env "b") * env "C"))) *
        Real.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result) =
            fun w => (((((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
            ((env "a") ^ 2 * env "C")) *
            ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            ((((env "b" * env "f") * (env "m" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) +
            ((1 * (((env "a") ^ 2 + (env "b") ^ 2))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "A" + (env "B" * Real.tan ((env "e" + (env "f" * t))))) +
        (env "C" * (Real.tan ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have eA : (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m = P
    generalize Real.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.conditions rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body
    rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : ((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
      ((env "a") ^ 2 * env "C") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hn2 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hn3_0 : env "b" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hn2, hn3_0,
        hn3_1, hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        (((env "b" * env "B") + (env "a" * (env "A" + ((-1) * env "C")))) +
        (((-1) *
        (((env "A" * env "b") + (((-1) * env "a") * env "B")) + (((-1) * env "b") * env "C"))) *
        Complex.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result) =
            fun w => (((((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
            ((env "a") ^ 2 * env "C")) *
            ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            ((((env "b" * env "f") * (env "m" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) +
            ((1 * (((env "a") ^ 2 + (env "b") ^ 2))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "A" + (env "B" * Complex.tan ((env "e" + (env "f" * t))))) +
        (env "C" * (Complex.tan ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have eA : (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m = P
    generalize Complex.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction
  _root_.OSR.Rubi.rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting
  _root_.OSR.Rubi.rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction
  _root_.OSR.Rubi.rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting
  _root_.OSR.Rubi.rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction
  _root_.OSR.Rubi.rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction
  _root_.OSR.Rubi.rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution
  _root_.OSR.Rubi.rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.4.1 #12: raising `m` by 1. -/
theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.conditions
      rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body
      rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hn2, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : A * b ^ 2 + -(a * b * B) + a ^ 2 * C = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hb20
  grind

theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_real : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_off_all_cuts : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_complex : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction_holds_complex_integer_exponents : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction, rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction_holds_complex : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction, rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction_holds_real : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction, rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction_holds_real_integer_exponents : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction, rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_real_integer_exponents
