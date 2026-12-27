module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_04_02.StatedRules001To023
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

/-! # Rubi section 4.3.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "c")) (.var "d"))) (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "C"))) (.app2 .mul (.var "B") (.var "d")))) (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "c")) (.var "d"))) (.app2 .mul (.var "A") (.pow (.var "d") (.int 2)))))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "C"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "A")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.var "d")))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0)]
  priority := 12834
  description := "RUBI 4.3.4.2 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):4" "4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m#4"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.conditions rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body
    rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hn1 : (env "c") ^ 2 + (env "d") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hn3_0 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc3
  have hn3_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "c" + env "d" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hn1, hn3_0, hn3_1,
        hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "c" +
        (env "d" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        (((((env "a" * env "d") *
        (((env "A" * env "c") + (((-1) * env "c") * env "C")) + (env "B" * env "d"))) +
        (env "b" *
        ((((env "c") ^ 2 * env "C") + ((((-1) * env "B") * env "c") * env "d")) +
        (env "A" * (env "d") ^ 2)))) +
        ((env "d" *
        (((((((env "A" * env "b") * env "c") + ((env "a" * env "B") * env "c")) +
        ((((-1) * env "b") * env "c") * env "C")) + ((((-1) * env "a") * env "A") * env "d")) +
        ((env "b" * env "B") * env "d")) + ((env "a" * env "C") * env "d"))) *
        Real.tan ((env "e" + (env "f" * t))))) +
        (((env "b" * env "C") * ((env "c") ^ 2 + (env "d") ^ 2)) *
        (Real.tan ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result) =
            fun w => (((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
            ((((env "c") ^ 2 * env "C") + ((((-1) * env "B") * env "c") * env "d")) +
            (env "A" * (env "d") ^ 2))) *
            ((env "c" + (env "d" * Real.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((((env "d") ^ 2 * env "f") * (env "n" + 1)) * ((env "c") ^ 2 + (env "d") ^ 2)))⁻¹) +
            ((1 * ((env "d" * ((env "c") ^ 2 + (env "d") ^ 2)))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * t))))) *
        ((env "c" + (env "d" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m)) *
        ((env "A" + (env "B" * Real.tan ((env "e" + (env "f" * t))))) +
        (env "C" * (Real.tan ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "c" + env "d" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "c" + env "d" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "d")).const_add (env "c")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have eA : (env "c" + env "d" * Real.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "c" + env "d" * Real.tan (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Real.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "c" + env "d" * Real.tan (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "c" + env "d" * Real.tan (env "e" + env "f" * t)) ^ m = P
    generalize Real.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.conditions rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body
    rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hn1 : (env "c") ^ 2 + (env "d") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hn3_0 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc3
  have hn3_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "c" + env "d" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hn1, hn3_0,
        hn3_1, hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "c" +
        (env "d" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        (((((env "a" * env "d") *
        (((env "A" * env "c") + (((-1) * env "c") * env "C")) + (env "B" * env "d"))) +
        (env "b" *
        ((((env "c") ^ 2 * env "C") + ((((-1) * env "B") * env "c") * env "d")) +
        (env "A" * (env "d") ^ 2)))) +
        ((env "d" *
        (((((((env "A" * env "b") * env "c") + ((env "a" * env "B") * env "c")) +
        ((((-1) * env "b") * env "c") * env "C")) + ((((-1) * env "a") * env "A") * env "d")) +
        ((env "b" * env "B") * env "d")) + ((env "a" * env "C") * env "d"))) *
        Complex.tan ((env "e" + (env "f" * t))))) +
        (((env "b" * env "C") * ((env "c") ^ 2 + (env "d") ^ 2)) *
        (Complex.tan ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result) =
            fun w => (((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
            ((((env "c") ^ 2 * env "C") + ((((-1) * env "B") * env "c") * env "d")) +
            (env "A" * (env "d") ^ 2))) *
            ((env "c" + (env "d" * Complex.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((((env "d") ^ 2 * env "f") * (env "n" + 1)) * ((env "c") ^ 2 + (env "d") ^ 2)))⁻¹) +
            ((1 * ((env "d" * ((env "c") ^ 2 + (env "d") ^ 2)))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * t))))) *
        ((env "c" + (env "d" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m)) *
        ((env "A" + (env "B" * Complex.tan ((env "e" + (env "f" * t))))) +
        (env "C" * (Complex.tan ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "c" + env "d" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "c" + env "d" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "d")).const_add (env "c")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have eA : (env "c" + env "d" * Complex.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "c" + env "d" * Complex.tan (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Complex.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "c" + env "d" * Complex.tan (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "c" + env "d" * Complex.tan (env "e" + env "f" * t)) ^ m = P
    generalize Complex.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_04_02Rule001TwoPowersOfLinearInTanTimesQuadraticInTanRewriting
  _root_.OSR.Rubi.rubi04_03_04_02Rule015TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy
  _root_.OSR.Rubi.rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction
  _root_.OSR.Rubi.rubi04_03_04_02Rule014TwoPowersOfLinearInTanTimesQuadraticInTanReduction
  _root_.OSR.Rubi.rubi04_03_04_02Rule002TwoPowersOfLinearInTanTimesQuadraticBinomialInTanRewriting
  _root_.OSR.Rubi.rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy
  _root_.OSR.Rubi.rubi04_03_04_02Rule006LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionListCopy
  _root_.OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.4.2 #4: raising `n` by 1. -/
theorem rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.conditions
      rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body
      rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (c + d * I.tan (e + f * t)) n = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : c + d * tn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb20
  grind

theorem rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_real : rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_off_all_cuts : rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_complex : rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction_holds_complex_integer_exponents : rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction, rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction_holds_complex : rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction, rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction_holds_real : rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction, rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction_holds_real_integer_exponents : rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction, rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_real_integer_exponents
