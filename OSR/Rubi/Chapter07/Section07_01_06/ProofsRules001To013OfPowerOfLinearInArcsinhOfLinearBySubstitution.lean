module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules001To016
public import OSR.SymbolicDerivative.Laws
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07.Lemmas
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase.HoldsIn I := by
  refine Toolkit.reduction_holds_of_constant_right_factor C rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase.conditions Toolkit.powerMOfLinearEF (Toolkit.powerOfAPlusBTimesFunction .arcsinh "n" (Toolkit.linearExpression "c" "d"))
    (Toolkit.powerOfAPlusBTimesFunction .arcsinh "n" (.var "c")) (by decide) (by simp [Toolkit.powerMOfLinearEF, Toolkit.linearExpression, Defined, IsDifferentiable, Expr.varList, imp_iff_not_or, or_comm]) ?_
  intro env hc t
  have hd := hc (.eq (.var "d") (.int 0)) (by simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase])
  norm_num [Condition.Holds, Defined, eval] at hd
  simp [Toolkit.powerOfAPlusBTimesFunction, Toolkit.linearExpression, Defined, eval, hd]

theorem rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase_holds_real_integer_exponents : rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase.Holds .real :=
  rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase_holds_complex_integer_exponents : rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase.Holds .complex :=
  rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19695
  description := "RUBI 7.1.6 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:2" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#2"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.Holds .complex := by
  refine Section07.linear_substitution_holds_complex rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.body rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.integrals.head!.2 rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.conditions
    (by simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate]) ?_
  intro env hd v
  simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, Defined, eval, Toolkit.complex_toInt_neg_one, hd, Section07.linear_after_shift_substitution_eq env hd]

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.var "x")))) (.var "n")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19055
  description := "RUBI 7.1.6 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:1" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.conditions
    rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.body rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.result rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.integrals
    rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkp : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.body →
      (k < 0 → env "a" + env "b" * Real.arsinh (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
    exact h
  have h0 := hD t hF.self_of_nhds
  have hcA : ContinuousAt (fun u : ℝ => env "a" + env "b" * Real.arsinh u)
      (env "c" + env "d" * t) :=
    continuousAt_const.add (continuousAt_const.mul Real.continuous_arsinh.continuousAt)
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      k < 0 → env "a" + env "b" * Real.arsinh u ≠ 0 := by
    by_cases hk : k < 0
    · filter_upwards [hcA.tendsto.eventually (eventually_ne_nhds (h0 hk))] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, substitutedValueAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simpa [Defined, eval, FieldInterpretation.real, hkp] using hu
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.arsinh (env "c" + env "d" * t)) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkp]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.integrals.map (·.1))
            rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.substs Φ "x" w) rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, eval, FieldInterpretation.real, hkp]
      field_simp

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.conditions
    rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.body rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.result rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.integrals
    rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hlin : ∀ w, (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
      env "f" * (env "c" + env "d" * w) * (env "d")⁻¹ = env "e" + env "f" * w := by
    intro w
    field_simp
    ring
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.body →
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
        (k < 0 → env "a" + env "b" * Real.arsinh (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
    tauto
  obtain ⟨hm0, hA0⟩ := hD t hF.self_of_nhds
  have hcA : ContinuousAt (fun u : ℝ => env "a" + env "b" * Real.arsinh u)
      (env "c" + env "d" * t) :=
    continuousAt_const.add (continuousAt_const.mul Real.continuous_arsinh.continuousAt)
  have hnA : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      k < 0 → env "a" + env "b" * Real.arsinh u ≠ 0 := by
    by_cases hk : k < 0
    · filter_upwards [hcA.tendsto.eventually (eventually_ne_nhds (hA0 hk))] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  have hcf : ContinuousAt (fun u : ℝ => (env "d" * env "e" + -(env "c" * env "f")) *
      (env "d")⁻¹ + env "f" * u * (env "d")⁻¹) (env "c" + env "d" * t) := by
    fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      (m < 0 → (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
        env "f" * u * (env "d")⁻¹ ≠ 0) ∧ (k < 0 → env "a" + env "b" * Real.arsinh u ≠ 0) := by
    by_cases hmn : m < 0
    · have hv : (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
          env "f" * (env "c" + env "d" * t) * (env "d")⁻¹ ≠ 0 := by
        rw [hlin]; exact hm0 hmn
      filter_upwards [hcf.tendsto.eventually (eventually_ne_nhds hv), hnA] with u h0 hu
      exact ⟨fun _ => h0, hu⟩
    · filter_upwards [hnA] with u hu
      exact ⟨fun h => absurd h hmn, hu⟩
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, substitutedValueAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one]
      tauto
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "e" + env "f" * t) ^ m *
            (env "a" + env "b" * Real.arsinh (env "c" + env "d" * t)) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, hlin]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.integrals.map (·.1))
            rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.substs Φ "x" w) rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, eval, FieldInterpretation.real, hkm, hkp]
      field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.6 #1: rewriting as another integral. -/
theorem rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.conditions
      rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.body rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.result
      rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.integrals rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hban := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c + d * x) ^ 2) hba (fun x => by ring)
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c + d * x) ^ 2) 2 := hban.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c + d * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c + d * x) ^ 2) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne_zero_of_root_ne_zero hbar2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arcsinh x :=
    ic.arcsinh_nhds _ hba.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arcsinh x) n :=
    (((hasDerivAt_fun_comp (f := fun x => x) (ic.hasDerivAt_arcsinh (r := 1 + (c + d * t) ^ 2) hba.self_of_nhds
      (by ring)) (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  clear hu1 hu2 hba hbb hbar2 hbas2 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c + d * t)) n = W1 at *
  generalize I.root (1 + (c + d * t) ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c + d * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  field_simp

theorem rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_real : rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_off_all_cuts : rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_complex : rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 7.1.6 #2: rewriting as another integral. -/
theorem rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.conditions
      rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.body rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.result
      rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.integrals rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn1 := hcs
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c + d * x) ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c + d * x) ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c + d * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c + d * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arcsinh x :=
    ic.arcsinh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arcsinh x) n :=
    (((hasDerivAt_fun_comp (f := fun x => x) (ic.hasDerivAt_arcsinh (r := 1 + (c + d * t) ^ 2) hbb.self_of_nhds
      (by ring)) (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c + d * t)) n = W1 at *
  generalize I.root (1 + (c + d * t) ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c + d * t) = z2 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  field_simp

theorem rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_real : rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_off_all_cuts : rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_complex : rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 7.1.6 #2: rewriting as another integral. -/
theorem rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase.conditions
      rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase.body rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase.result
      rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase.integrals := by
  intro env hcs t hF
  simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase, Toolkit.powerOfAPlusBTimesFunction, Toolkit.powerMOfLinearEF, Toolkit.linearExpression,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hd00 : d = 0 := by tauto
  simp only [hd00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb, hbc⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbc := hbb.self_of_nhds
  have hbcc := hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh c) n = W1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize I.fn UnaryOperation.arcsinh c = z1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase_holds_real : rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase.HoldsForAllExponents .real :=
  rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase_holds_complex : rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi07_01_06Rule003QuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_01_06Rule003QuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.x rubi07_01_06Rule003QuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.conditions rubi07_01_06Rule003QuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.body rubi07_01_06Rule003QuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.result
      rubi07_01_06Rule003QuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.integrals rubi07_01_06Rule003QuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) ?_
        simp [evalWithPowers, show rubi07_01_06Rule003QuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi07_01_06Rule003QuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_01_06Rule003QuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution .real :=
  rubi07_01_06Rule003QuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_01_06Rule003QuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_01_06Rule003QuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_06Rule003QuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_01_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_01_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.x rubi07_01_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.conditions rubi07_01_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.body rubi07_01_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.result
      rubi07_01_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.integrals rubi07_01_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalWithPowers, show rubi07_01_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi07_01_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_01_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution .real :=
  rubi07_01_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_01_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_01_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitution_holds_complex : rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitution, rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate]) (by simp)
    rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitution_holds_real : rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitution, rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate]) (by simp)
    rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitution_holds_real_integer_exponents : rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitution, rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate]) (by simp)
    rubi07_01_06Rule001PowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution_holds_complex_integer_exponents : rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution, rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate]) (by simp)
    rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution_holds_complex : rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution, rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate]) (by simp)
    rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution_holds_real : rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution, rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate]) (by simp)
    rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution_holds_real_integer_exponents : rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitution, rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate]) (by simp)
    rubi07_01_06Rule002LinearPowerTimesPowerOfLinearInArcsinhOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting.conditions rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting.body rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting.result rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => H7 (by linear_combination h)
  have ha1 : (a * c⁻¹ + b * P.pow x n * c⁻¹)⁻¹ = c * (a + b * P.pow x n)⁻¹ := by field_simp
  simp only [ha1]
  have hn2 : a * c⁻¹ + b * P.pow x n * c⁻¹ ≠ 0 := by
    rw [show a * c⁻¹ + b * P.pow x n * c⁻¹ = ((P.pow x n
        * b + a)) / (c) by (generalize P.pow x n = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (H2)
  exact ⟨⟨⟨⟨⟨H2, H6, H2⟩, hn2⟩, H8⟩, H9⟩, trivial⟩

theorem rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting_holds_real : rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting.HoldsForAllExponents .real := rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting_holds_off_all_cuts : rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting.HoldsOffAllCuts .complex := rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting_holds_complex : rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting_holds_off_all_cuts

end

end OSR.Rubi
