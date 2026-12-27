module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_04_01.StatedRules001To015
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_03.Lemmas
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

/-- integration.rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.var "x")) (.var "m")))]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["a", "b", "e", "f", "A", "C", "m"]
  conditions := [.eq (.var "A") (.var "C"),
    .ne (.app2 .mul (.var "b") (.var "f")) (.int 0)]
  priority := 19368
  description := "RUBI 4.3.4.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):2" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#2"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section04_03_04_01.hasDerivAt_cot_linear_complex {e f t : ℂ} (hs : Complex.sin (e + f * t) ≠ 0) :
    HasDerivAt (fun w => Complex.cot (e + f * w)) (-f / Complex.sin (e + f * t) ^ 2) t := by
  have hL : HasDerivAt (fun w => e + f * w) f t := by
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  have h := ((Complex.hasDerivAt_cos (e + f * t)).div (Complex.hasDerivAt_sin (e + f * t)) hs).comp
    t hL
  have hf : (fun w => Complex.cot (e + f * w)) =
      (Complex.cos / Complex.sin) ∘ fun w => e + f * w := by
    funext v; simp [Complex.cot_eq_cos_div_sin]
  rw [hf]
  refine h.congr_deriv ?_
  have := Complex.sin_sq_add_cos_sq (e + f * t)
  field_simp
  linear_combination -f * this

theorem rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.conditions
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.body rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.result rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.integrals
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.substs
  intro env hc t hF
  have hAC : env "A" = env "C" := by
    have h := hc (.eq (.var "A") (.var "C")) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW : env "b" * env "f" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
        (m < 0 → env "a" + env "b" * Real.cot (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "b" * Real.cot (env "e" + env "f" * t)),
      m < 0 → env "a" + u ≠ 0 := by
    by_cases hm : m < 0
    · have hcont : ContinuousAt (fun u : ℝ => env "a" + u)
          (env "b" * Real.cot (env "e" + env "f" * t)) := by fun_prop
      filter_upwards [hcont.tendsto.eventually (eventually_ne_nhds (hA0 hm))] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hm
  have hsub : substitutedValueAt FieldInterpretation.real env rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.substs "x" "I1" t =
      env "b" * Real.cot (env "e" + env "f" * t) := by
    simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.real, (hD w hw).1]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simpa [Defined, eval, FieldInterpretation.real, hkm] using hu
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hW]
    · simp only [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.cot (env "e" + env "f" * t)) ^ m)
          (env "b" * Real.cot (env "e" + env "f" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkm]
      have hL : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hT := (Toolkit.hasDerivAt_real_cot_linear hc0).const_mul (env "b")
      have h := (hΦ'.comp t hT).const_mul (-env "A" * (env "b" * env "f")⁻¹)
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.integrals.map (·.1))
            rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.substs Φ "x" w) rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.result) =
          fun w => -env "A" * (env "b" * env "f")⁻¹ *
            Φ "I1" (env "b" * Real.cot (env "e" + env "f" * w)) := by
        funext w
        simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.body =
          (env "a" + env "b" * Real.cot (env "e" + env "f" * t)) ^ m *
            (env "A" + env "C" * Real.cot (env "e" + env "f" * t) ^ 2) := by
        simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
      rw [hEF, ← hAC]
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
      have hb : env "b" ≠ 0 := left_ne_zero_of_mul hW
      have hf : env "f" ≠ 0 := right_ne_zero_of_mul hW
      rw [Real.cot_eq_cos_div_sin]
      generalize (env "a" + env "b" * (Real.cos (env "e" + env "f" * t) /
        Real.sin (env "e" + env "f" * t))) ^ m = P
      generalize Real.sin (env "e" + env "f" * t) = S at hc0 hsc ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hsc ⊢
      field_simp
      linear_combination (-(env "A" * P)) * hsc

theorem rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.Holds .complex := by
  show SubstitutionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.conditions
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.body rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.result rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.integrals
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.substs
  intro env hc t hF
  have hAC : env "A" = env "C" := by
    have h := hc (.eq (.var "A") (.var "C")) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW : env "b" * env "f" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.body →
      Complex.sin (env "e" + env "f" * w) ≠ 0 ∧
        (m < 0 → env "a" + env "b" * Complex.cot (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
    tauto
  obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
  have hnear : ∀ᶠ u : ℂ in 𝓝 (env "b" * Complex.cot (env "e" + env "f" * t)),
      m < 0 → env "a" + u ≠ 0 := by
    by_cases hm : m < 0
    · have hcont : ContinuousAt (fun u : ℂ => env "a" + u)
          (env "b" * Complex.cot (env "e" + env "f" * t)) := by fun_prop
      filter_upwards [hcont.tendsto.eventually (eventually_ne_nhds (hA0 hm))] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hm
  have hsub : substitutedValueAt FieldInterpretation.complex env rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.substs "x" "I1" t =
      env "b" * Complex.cot (env "e" + env "f" * t) := by
    simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.complex]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.complex, (hD w hw).1]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simpa [Defined, eval, FieldInterpretation.complex, hkm] using hu
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_complex_neg_one, hW]
    · simp only [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Complex.cot (env "e" + env "f" * t)) ^ m)
          (env "b" * Complex.cot (env "e" + env "f" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.complex, hkm]
      have hL : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hT := (Section04_03_04_01.hasDerivAt_cot_linear_complex hc0).const_mul (env "b")
      have h := (hΦ'.comp t hT).const_mul (-env "A" * (env "b" * env "f")⁻¹)
      have hfun : (fun w => eval FieldInterpretation.complex
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.complex env (rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.integrals.map (·.1))
            rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.substs Φ "x" w) rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.result) =
          fun w => -env "A" * (env "b" * env "f")⁻¹ *
            Φ "I1" (env "b" * Complex.cot (env "e" + env "f" * w)) := by
        funext w
        simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.body =
          (env "a" + env "b" * Complex.cot (env "e" + env "f" * t)) ^ m *
            (env "A" + env "C" * Complex.cot (env "e" + env "f" * t) ^ 2) := by
        simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
      rw [hEF, ← hAC]
      have hsc := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
      have hb : env "b" ≠ 0 := left_ne_zero_of_mul hW
      have hf : env "f" ≠ 0 := right_ne_zero_of_mul hW
      rw [Complex.cot_eq_cos_div_sin]
      generalize (env "a" + env "b" * (Complex.cos (env "e" + env "f" * t) /
        Complex.sin (env "e" + env "f" * t))) ^ m = P
      generalize Complex.sin (env "e" + env "f" * t) = S at hc0 hsc ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hsc ⊢
      field_simp
      linear_combination (-(env "A" * P)) * hsc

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
/-- 4.3.4.1 #2: rewriting as another integral. -/
theorem rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd2 : ∀ a b t, I.fnDefined .cot (a + b * t) →
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(1 + I.fn .cot (a + b * t) ^ 2) * b) t) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.conditions
      rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.body
      rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.result rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.integrals
        rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A, env
    "C" = C at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hb, hf⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, I.fnDefined .cot (e + f * x) := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .cot (e + f * x)) m := by tauto
  have h2 : P.powDefined (a + 1 * (b * I.fn .cot (e + f * t))) m := by simpa using hb2.self_of_nhds
  refine ⟨⟨hb1, by simpa using K.defined_affine_nhds h2⟩, fun Φ h1 => ⟨Or.inl ⟨hb, hf⟩, ?_⟩⟩
  refine ((h1.comp t ((cotd2 e f t hb1.self_of_nhds).const_mul b)).const_mul _).neg.congr_deriv ?_
  field_simp

theorem rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_real : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_03.hasDerivAt_real_cot_linear

theorem rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_off_all_cuts : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_03.hasDerivAt_complex_cot_linear

theorem rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_complex : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution_holds_complex_integer_exponents : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution, rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution_holds_complex : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution, rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution_holds_real : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution, rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution_holds_real_integer_exponents : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution, rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_real_integer_exponents
