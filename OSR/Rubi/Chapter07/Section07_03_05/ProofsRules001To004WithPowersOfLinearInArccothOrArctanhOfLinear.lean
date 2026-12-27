module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_03_05.StatedRules001To020
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19061
  description := "RUBI 7.3.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:1" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#1"

/-- integration.rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19704
  description := "RUBI 7.3.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:2" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#2"

/-- integration.rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19635
  description := "RUBI 7.3.5 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:1" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#1"

/-- integration.rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19380
  description := "RUBI 7.3.5 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:2" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#2"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents : rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.conditions
    rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals
    rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body →
      -1 < env "c" + env "d" * w ∧ env "c" + env "d" * w < 1 := by
    intro w h
    simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, hk0] at h
    tauto
  obtain ⟨h1, h2⟩ := hD t hF.self_of_nhds
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t), -1 < u ∧ u < 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds h1, isOpen_Iio.mem_nhds h2] with u hu hv
    exact ⟨hu, hv⟩
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, substitutedValueAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, FieldInterpretation.real, hkp, hk0, hu.1, hu.2]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkp]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals.map (·.1))
            rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs Φ "x" w) rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, eval, FieldInterpretation.real, hkp]
      field_simp

theorem rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.conditions
    rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.body rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.result rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.integrals
    rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.substs
  exact rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

theorem rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents : rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.conditions
    rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals
    rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body →
      env "c" + env "d" * w ≠ 0 ∧
        (-1 < (env "c" + env "d" * w)⁻¹ ∧ (env "c" + env "d" * w)⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, hk0, Toolkit.intValue_real_neg_one] at h
    tauto
  obtain ⟨h0, h1, h2⟩ := hD t hF.self_of_nhds
  have hinv : ContinuousAt (fun u : ℝ => u⁻¹) (env "c" + env "d" * t) :=
    continuousAt_inv₀ h0
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t), u ≠ 0 ∧ (-1 < u⁻¹ ∧ u⁻¹ < 1) := by
    filter_upwards [eventually_ne_nhds h0, hinv.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
      hinv.tendsto.eventually (isOpen_Iio.mem_nhds h2)] with u h0 hu hv
    exact ⟨h0, hu, hv⟩
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, substitutedValueAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, FieldInterpretation.real, hkp, hk0, Toolkit.intValue_real_neg_one, hu.1, hu.2.1, hu.2.2]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals.map (·.1))
            rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs Φ "x" w) rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one]
      field_simp

theorem rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate.conditions
    rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate.body rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate.result rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate.integrals
    rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionNondegenerate.substs
  exact rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- rubi732r3U: rewriting as the same integral. -/
theorem rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated.conditions
      rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated.body rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated.result
      rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated_holds_real : rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated_holds_complex : rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule003PowerOfLinearInArctanhOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- rubi732r4U: rewriting as the same integral. -/
theorem rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated.conditions
      rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated.body rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated.result
      rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated_holds_real : rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated_holds_complex : rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule004PowerOfLinearInArccothOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
