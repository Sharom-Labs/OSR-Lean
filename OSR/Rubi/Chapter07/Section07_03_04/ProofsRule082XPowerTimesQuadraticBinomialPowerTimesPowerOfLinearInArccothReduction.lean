module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules076To082OfXPowerAndQuadraticBinomialPowerByReduction
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:94"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15203
  description := "RUBI 7.3.1 #94"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:94" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#94"

/-- integration.rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:74"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15222
  description := "RUBI 7.3.4 #74"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:74" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#74"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : env "d" * env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m")
      (.int 1))) (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hmq : env "m" + 2 * env "q" + 3 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3))
      (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hd, hf⟩, hm1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hq : env "q" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hp : env "p" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hl : 0 < l := by rw [hp] at hpos; exact_mod_cast hpos
  have hl0 : ¬ l < 0 := by omega
  have hl1 : ¬ l - 1 < 0 := by omega
  have hl1' : ¬ l < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have eq1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have ep : intValue? (env "p" + -1) = some (l - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have ep' : intValue? (env "p" - 1) = some (l - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body →
      (k < 0 → env "d" + env "e" * w ^ 2 ≠ 0) ∧ (¬ env "c" = 0 ∧ ¬ w = 0) ∧
        (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hl0] at h
    tauto
  obtain ⟨hk0, ⟨hcz, ht0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have hft : env "f" * t ≠ 0 := mul_ne_zero hf ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, em1, hkq, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hl1, hf, hB.2.1.1,
      hB.2.1.2, hB.2.2.1, hB.2.2.2]
    exact hB.1
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, eq1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hd,
      hf, hm1, hl0, hB.2.1.1, hB.2.1.2, hB.2.2.1, hB.2.2.2]
    intro h
    exact hB.1 (by omega)
  · simp only [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (j + 1) * (env "d" + env "e" * t ^ 2) ^ k *
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l - 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, hkq, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => (env "f" * w) ^ (j + 1) * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ l *
            (env "d" * env "f" * (env "m" + 1))⁻¹ +
          -env "b" * env "c" * env "p" * (env "f" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, eq1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body =
        (env "f" * t) ^ j * (env "d" + env "e" * t ^ 2) ^ k *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l := by
      simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hz : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hz0 : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    have hA := ((Section07_03.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hFj := (hasDerivAt_zpow (j + 1) _ (Or.inl hft)).comp t
      ((hasDerivAt_id' t).const_mul (env "f"))
    have hQ := (hasDerivAt_zpow (k + 1) _ hz).comp t (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hP := (hasDerivAt_zpow l _ (Or.inr hl.le)).comp t hA
    refine ((((hFj.mul hQ).mul hP).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, add_sub_cancel_right]
    rw [zpow_add_one₀ hft, Toolkit.real_zpow_succ_of _ _ hz0]
    have hAl : (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l - 1) *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) := by
      have := Toolkit.real_zpow_succ_of (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) (l - 1)
        (Or.inr (by omega))
      rwa [sub_add_cancel] at this
    rw [hAl]
    have hj1r : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hk1r : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    have hlr : ((l : ℤ) : ℝ) = env "p" := hp.symm
    rw [hj1r, hk1r, hlr]
    have hD := Section07_03.one_sub_mul_sq_ne_zero_of_inv_lt_one hct h1 h2
    have hD' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD
    have hdenD : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    have hmv : env "m" = -2 * env "q" - 3 := by linear_combination hmq
    generalize (env "f" * t) ^ j = P
    generalize (env "d" + env "e" * t ^ 2) ^ k = Q
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l - 1) = R
    generalize env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ = T
    rw [hdenD, he']
    field_simp
    rw [hmv]
    ring

theorem rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate.conditions rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate.body
    rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate.result rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate.integrals
  exact rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #94: raising `m` by 1 and lowering `p` by 1. -/
theorem rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, he2, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hbe.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbd.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p / (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W4 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) (m + 1) = W5 at *
  generalize P.pow (f * t) m = W6 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz7 : a + b * z1 = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz7
  grind

theorem rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

theorem rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01, rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01, rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01, rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_complex : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_real : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_real_integer_exponents : rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents
