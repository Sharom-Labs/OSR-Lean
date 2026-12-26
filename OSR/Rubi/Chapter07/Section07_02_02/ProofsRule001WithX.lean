module

public import OSR.Calculus
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Semantics
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseHyperbolicCosine

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .tanh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1))))))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 19385
  description := "RUBI 7.2.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n:1" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n.m#1"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.conditions
    rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.body rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.result rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.integrals
    rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.substs
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "n" := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.body →
      (k < 0 → env "a" + env "b" * Real.arcosh (env "c" * w) ≠ 0) ∧ 1 ≤ env "c" * w ∧
        w ≠ 0 := by
    intro w h
    simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one] at h
    tauto
  have h0 := (hD t hF.self_of_nhds).1
  have hct := Toolkit.one_lt_mul_of_eventually_one_le (hF.mono fun w hw => (hD w hw).2.1)
  have ht0 := (hD t hF.self_of_nhds).2.2
  have hcz : env "c" ≠ 0 := by
    intro h; rw [h, zero_mul] at hct; linarith
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "a" + env "b" * Real.arcosh (env "c" * t)),
      k < 0 → u ≠ 0 := by
    by_cases hk : k < 0
    · filter_upwards [eventually_ne_nhds (h0 hk)] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.substs "x" "I1" t =
      env "a" + env "b" * Real.arcosh (env "c" * t) := by
    simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.real, (hD w hw).2.1]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simpa [Defined, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, hb] using hu
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hb]
    · simp only [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have harg : -(env "a" * (env "b")⁻¹) +
          (env "a" + env "b" * Real.arcosh (env "c" * t)) * (env "b")⁻¹ =
          Real.arcosh (env "c" * t) := by field_simp; ring
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k *
            Real.tanh (Real.arcosh (env "c" * t)))
          (env "a" + env "b" * Real.arcosh (env "c" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, harg,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      have hA := ((Toolkit.hasDerivAt_arcosh_const_mul hct).const_mul (env "b")).const_add (env "a")
      have h := (hΦ'.comp t hA).const_mul (env "b")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.integrals.map (·.1))
            rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.substs Φ "x" w) rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.result) =
          fun w => (env "b")⁻¹ *
            Φ "I1" (env "a" + env "b" * Real.arcosh (env "c" * w)) := by
        funext w
        simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate.body =
          (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k * t⁻¹ := by
        simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionNondegenerate, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one]
      rw [hEF, Real.tanh_arcosh hct.le,
        show (env "c" * t) ^ 2 - 1 = (1 + env "c" * t) * (-1 + env "c" * t) by ring,
        Real.sqrt_mul (by linarith)]
      have n1 : Real.sqrt (1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have n2 : Real.sqrt (-1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp

end

end OSR.Rubi
