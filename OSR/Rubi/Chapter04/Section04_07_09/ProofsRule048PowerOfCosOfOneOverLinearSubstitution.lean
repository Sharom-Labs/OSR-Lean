module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules032To079WithSinOrCosOfFunctionOrReciprocal
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:48"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .mul (.var "a") (.var "x"))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19105
  description := "RUBI 4.7.9 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:48" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#48"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.conditions
    rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.body rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.result rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.integrals
    rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.substs
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  have hk : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkn] at h'
    exact_mod_cast h'
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.body →
      env "c" + env "d" * w ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one] at h
    tauto
  have hL0 := hD t hF.self_of_nhds
  have hu0 : (env "c" + env "d" * t)⁻¹ ≠ 0 := inv_ne_zero hL0
  have hsub : substitutedValueAt FieldInterpretation.real env rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.substs "x" "I1" t =
      (env "c" + env "d" * t)⁻¹ := by
    simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
  have hpos : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t)⁻¹, u ≠ 0 := eventually_ne_nhds hu0
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hD w hw]
    · rw [hsub]
      filter_upwards [hpos] with u hu
      simp [Defined, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hu, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hd]
    · simp only [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          (Real.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k * ((env "c" + env "d" * t) ^ 2))
          (env "c" + env "d" * t)⁻¹ := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
      have h := (hΦ'.comp t (hL.inv hL0)).const_mul (-(env "d")⁻¹)
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.integrals.map (·.1))
            rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.substs Φ "x" w) rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.result) =
          fun w => -(env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w)⁻¹ := by
        funext w
        simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.body =
          Real.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k := by
        simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one]
      rw [hEF]
      generalize Real.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k = R
      field_simp

theorem rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.Holds .complex := by
  show SubstitutionHolds FieldInterpretation.complex "x" rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.conditions
    rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.body rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.result rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.integrals
    rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.substs
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkn] at h
  have hk : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkn] at h'
    have h'' : (0 : ℝ) < k := by simpa using h'
    exact_mod_cast h''
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.body →
      env "c" + env "d" * w ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, Toolkit.intValue_complex_neg_one] at h
    tauto
  have hL0 := hD t hF.self_of_nhds
  have hu0 : (env "c" + env "d" * t)⁻¹ ≠ 0 := inv_ne_zero hL0
  have hsub : substitutedValueAt FieldInterpretation.complex env rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.substs "x" "I1" t =
      (env "c" + env "d" * t)⁻¹ := by
    simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
  have hpos : ∀ᶠ u : ℂ in 𝓝 (env "c" + env "d" * t)⁻¹, u ≠ 0 := eventually_ne_nhds hu0
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hD w hw]
    · rw [hsub]
      filter_upwards [hpos] with u hu
      simp [Defined, eval, FieldInterpretation.complex, hkn, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hu, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_complex_neg_one, hd]
    · simp only [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          (Complex.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k * ((env "c" + env "d" * t) ^ 2))
          (env "c" + env "d" * t)⁻¹ := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.complex, hkn, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
      have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
      have h := (hΦ'.comp t (hL.inv hL0)).const_mul (-(env "d")⁻¹)
      have hfun : (fun w => eval FieldInterpretation.complex
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.complex env (rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.integrals.map (·.1))
            rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.substs Φ "x" w) rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.result) =
          fun w => -(env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w)⁻¹ := by
        funext w
        simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate.body =
          Complex.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k := by
        simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate, eval, FieldInterpretation.complex, hkn, Toolkit.intValue_complex_neg_one]
      rw [hEF]
      generalize Complex.cos (env "a" * (env "c" + env "d" * t)⁻¹) ^ k = R
      field_simp

end

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution_holds_complex_integer_exponents : rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution, rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate]) (by simp)
    rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution_holds_real_integer_exponents : rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitution, rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate]) (by simp)
    rubi04_07_09Rule048PowerOfCosOfOneOverLinearSubstitutionNondegenerate_holds_real_integer_exponents
