module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_04_01.StatedRules001To019
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.1 (a+b sin)^m (A+B sin+C sin^2):6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "B", "C", "m"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 12900
  description := "RUBI 4.1.4.1 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.1 (a+b sin)^m (A+B sin+C sin^2):6" "4 Trig functions/4.1 Sine/4.1.4.1 (a+b sin)^m (A+B sin+C sin^2).m#6"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.conditions rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body
    rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hb2 : env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hb : env "b" ≠ 0 := fun h => hb2 (by rw [h]; ring)
  have hrel : env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B")))
      (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hA : env "A" = (env "a" * env "b" * env "B" - env "a" ^ 2 * env "C") / env "b" ^ 2 := by
    field_simp; linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body →
      True ∧ (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := (hD w hw).2
    simp [Defined, eval, FieldInterpretation.real, em1] at h ⊢
    exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m +
        1) *
        (env "b" * env "B" - env "a" * env "C" + env "b" * env "C" *
            Real.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result) = fun w => (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
            (env "A" + env "B" * Real.sin (env "e" + env "f" * t) + env "C" *
            (Real.sin (env "e" + env "f" * t)) ^ 2) := by
      simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have e1 : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1, hA]
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = Q
    field_simp
    ring

theorem rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.conditions rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body
    rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hb2 : env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hb : env "b" ≠ 0 := fun h => hb2 (by rw [h]; ring)
  have hrel : env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B")))
      (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hA : env "A" = (env "a" * env "b" * env "B" - env "a" ^ 2 * env "C") / env "b" ^ 2 := by
    field_simp; linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body →
      True ∧ (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := (hD w hw).2
    simp [Defined, eval, FieldInterpretation.complex, em1] at h ⊢
    exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb]
  · simp only [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m + 1) *
        (env "b" * env "B" - env "a" * env "C" + env "b" * env "C" *
            Complex.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result) = fun w => (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
            (env "A" + env "B" * Complex.sin (env "e" + env "f" * t) + env "C" *
            (Complex.sin (env "e" + env "f" * t)) ^ 2) := by
      simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have e1 : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1, hA]
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = Q
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_04_01Rule007PowerOfLinearInSinTimesQuadraticBinomialInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule015PowerOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule014PowerOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.4.1 #6: raising `m` by 1. -/
theorem rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.conditions
      rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.body
      rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.result rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hg1 hb10
  grind

theorem rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_real : rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_off_all_cuts : rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_complex : rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting_holds_complex_integer_exponents : rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting, rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting_holds_complex : rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting, rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting_holds_real : rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting, rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting_holds_real_integer_exponents : rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting, rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewritingNondegenerate_holds_real_integer_exponents
