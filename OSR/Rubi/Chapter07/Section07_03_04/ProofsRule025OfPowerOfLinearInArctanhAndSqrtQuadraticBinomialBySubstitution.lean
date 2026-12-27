module

public import OSR.Calculus
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Semantics
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:39"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .sech (.var "x"))))]
  substs := [("I1", (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int 0)]
  priority := 19312
  description := "RUBI 7.3.1 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:39" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#39"

/-- integration.rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .sech (.var "x"))))]
  substs := [("I1", (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int 0)]
  priority := 19637
  description := "RUBI 7.3.4 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:19" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#19"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.conditions
    rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.integrals
    rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.substs
  intro env hc t hF
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hdpos : 0 < env "d" := by
    have h := hc (.gt (.var "d") (.int 0)) (by simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW : env "c" * Real.sqrt (env "d") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int 0))
      (by simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, hdpos.le] using h
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.body →
      -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, hk0, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨h1, h2⟩ := hD t hF.self_of_nhds
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.substs "x" "I1" t =
      Real.artanh (env "c" * t) := by
    simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, substitutedValueAt, eval, FieldInterpretation.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      have hw' := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hw'.1, hw'.2]
    · filter_upwards with u
      simp [Defined, eval, FieldInterpretation.real, hkp, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hdpos.le, hW]
    · simp only [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
            RealFunctions.sech (Real.artanh (env "c" * t))) (Real.artanh (env "c" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkp]
      have h := (hΦ'.comp t (Section07_03.hasDerivAt_artanh_mul h1 h2)).const_mul
        (env "c" * Real.sqrt (env "d"))⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.integrals.map (·.1))
            rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.substs Φ "x" w) rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.result) =
          fun w => (env "c" * Real.sqrt (env "d"))⁻¹ * Φ "I1" (Real.artanh (env "c" * w)) := by
        funext w
        simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.body =
          (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
            (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
        simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      rw [hEF]
      have hmem : env "c" * t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨h1, h2⟩
      have hY : 0 < 1 - (env "c" * t) ^ 2 := by
        have : (env "c" * t) ^ 2 < 1 := by
          rw [sq_lt_one_iff_abs_lt_one, abs_lt]; exact ⟨h1, h2⟩
        linarith
      have hsech : RealFunctions.sech (Real.artanh (env "c" * t)) = Real.sqrt (1 - (env "c" * t) ^ 2) := by
        rw [RealFunctions.sech, Real.cosh_artanh hmem]
        field_simp
      have hsq : Real.sqrt (env "d" + env "e" * t ^ 2) =
          Real.sqrt (env "d") * Real.sqrt (1 - (env "c" * t) ^ 2) := by
        rw [← Real.sqrt_mul hdpos.le, he']
        congr 1
        ring
      rw [hsech, hsq]
      have hs0 : Real.sqrt (1 - (env "c" * t) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hY).ne'
      have hs2 : Real.sqrt (1 - (env "c" * t) ^ 2) ^ 2 = 1 - (env "c" * t) ^ 2 :=
        Real.sq_sqrt hY.le
      have hcz : env "c" ≠ 0 := left_ne_zero_of_mul hW
      have hsd : Real.sqrt (env "d") ≠ 0 := right_ne_zero_of_mul hW
      have hD' : 1 - env "c" ^ 2 * t ^ 2 ≠ 0 := by rw [← mul_pow]; exact hY.ne'
      generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = R
      generalize Real.sqrt (1 - (env "c" * t) ^ 2) = s at hs0 hs2 ⊢
      rw [mul_pow] at hs2
      field_simp
      rw [hs2]

theorem rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions
    rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate.body rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate.result rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate.integrals
    rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate.substs
  exact rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

end OSR.Rubi
