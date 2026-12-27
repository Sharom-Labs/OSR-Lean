module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_04_01.StatedRules001To015
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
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

/-- integration.rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "C", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 13060
  description := "RUBI 4.3.4.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):4" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#4"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_real_integer_exponents : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.conditions rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.body
    rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.result rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.integrals
  intro env hc t hF
  have hb2 : env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hb : env "b" ≠ 0 := fun h => hb2 (by rw [h]; ring)
  have hrel : env "A" * env "b" ^ 2 + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2)))
      (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hAC : env "A" = -(env "a" ^ 2 * env "C") / env "b" ^ 2 := by
    field_simp; linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
      (m < 0 → env "a" + env "b" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := (hD w hw).2
    simp [Defined, eval, FieldInterpretation.real, em1, (hD w hw).1]
    exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ (m +
        1) * (env "a" + -env "b" * Real.tan (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.result) = fun w => -env "C" * (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.body =
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m *
            (env "A" + env "C" * Real.tan (env "e" + env "f" * t) ^ 2) := by
      simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have e1 : (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1, hAC]
    generalize (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m = Q
    field_simp
    ring

theorem rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_complex_integer_exponents : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.conditions rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.body
    rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.result rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.integrals
  intro env hc t hF
  have hb2 : env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hb : env "b" ≠ 0 := fun h => hb2 (by rw [h]; ring)
  have hrel : env "A" * env "b" ^ 2 + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2)))
      (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hAC : env "A" = -(env "a" ^ 2 * env "C") / env "b" ^ 2 := by
    field_simp; linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
      (m < 0 → env "a" + env "b" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := (hD w hw).2
    simp [Defined, eval, FieldInterpretation.complex, em1, (hD w hw).1]
    exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb]
  · simp only [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.tan (env "e" + env "f" * t)) ^ (m + 1) *
        (env "a" + -env "b" * Complex.tan (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.result) = fun w => -env "C" * (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.body =
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m *
            (env "A" + env "C" * Complex.tan (env "e" + env "f" * t) ^ 2) := by
      simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have e1 : (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1, hAC]
    generalize (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m = Q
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

/-- 4.3.4.1 #4: raising `m` by 1. -/
theorem rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.conditions
      rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.body
      rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.result rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  field_simp
  subst hz2
  clear hn1 hg1 hb20
  grind

theorem rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_real : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_off_all_cuts : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_complex : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting_holds_complex_integer_exponents : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting, rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting_holds_complex : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting, rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting_holds_real : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting, rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting_holds_real_integer_exponents : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting, rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_real_integer_exponents
