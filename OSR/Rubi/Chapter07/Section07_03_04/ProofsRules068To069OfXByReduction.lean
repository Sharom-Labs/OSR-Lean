module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules068To075WithPowersOfXAndQuadraticBinomialByReduction
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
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

/-- integration.rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:80"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 15226
  description := "RUBI 7.3.1 #80"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:80" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#80"

/-- integration.rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 15425
  description := "RUBI 7.3.4 #60"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:60" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#60"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "e" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q")
      (.int 1))) (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨-, he⟩, hq1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  have hcz : env "c" ≠ 0 := by rintro h; apply he; rw [he', h]; ring
  have hd : env "d" ≠ 0 := by rintro h; apply he; rw [he', h]; ring
  rcases hkq : intValue? (env "q") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq, Toolkit.intValue_real_neg_one] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkp, Toolkit.intValue_real_neg_one] at h
  have hq : env "q" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have e1 : intValue? (env "q" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have ep : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body →
      (j < 0 → env "d" + env "e" * w ^ 2 ≠ 0) ∧ (¬ env "c" = 0 ∧ ¬ w = 0) ∧ (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkp, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] at h
    tauto
  obtain ⟨hj0, ⟨-, ht0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hkq, ep, Toolkit.intValue_real_two, hb.2.1.1, hb.2.1.2, hb.2.2.1, hb.2.2.2, Toolkit.intValue_real_neg_one]
    exact ⟨hb.1, fun h => absurd h (by omega)⟩
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, he, hcz,
      hq1, hb.2.1.2, hb.2.2.1, hb.2.2.2]
    exact ⟨fun h => hb.1 (by omega), fun h => absurd h (by omega)⟩
  · simp only [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ j *
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkq, ep, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => (env "d" + env "e" * w ^ 2) ^ (j + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ k * (2 * env "e" * (env "q" + 1))⁻¹ +
          env "b" * env "p" * (2 * env "c" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w; simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body =
        t * (env "d" + env "e" * t ^ 2) ^ j *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k := by
      simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkq, hkp, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hz : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j < 0
      · exact Or.inl (hj0 h)
      · exact Or.inr (by omega)
    have hz0 : env "d" + env "e" * t ^ 2 ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (hj0 h)
      · exact Or.inr (by omega)
    have hA := ((Section07_03.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hPq := (hasDerivAt_zpow (j + 1) _ hz).comp t (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hPp := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hPq.mul hPp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hz0]
    have hAk : (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) := by
      have := Toolkit.real_zpow_succ_of (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) (k - 1)
        (Or.inr (by omega))
      rwa [sub_add_cancel] at this
    rw [hAk]
    have hj1 : ((j + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    rw [hj1, ← hp]
    have hD := Section07_03.one_sub_mul_sq_ne_zero_of_inv_lt_one hct h1 h2
    generalize (env "d" + env "e" * t ^ 2) ^ j = Q
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) = P
    generalize Real.artanh (env "c" * t)⁻¹ = T
    have hden : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    rw [hden, he']
    field_simp
    ring

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate.conditions rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate.body
    rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate.result rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionNondegenerate.integrals
  exact rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #80: lowering `p` by 1. -/
theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬(-(c ^ 2 * d)) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p / (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W4 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz6 : a + b * z1 = z6 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz6
  grind

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

theorem rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01, rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01, rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01, rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_complex : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_real : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_real_integer_exponents : rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h1 := h (.ne (.var "q") (.int (-1))) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01.conditions
        rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01.body rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01.result
        rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 2) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 2 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn3 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn4 : b * variableC * d * (p + 1) * (d + (-(variableC ^ 2 * d)) * x ^ 2) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) * (d + (-(variableC ^ 2 * d)) * x ^ 2) = (-1) * (p + 1) * b * variableC * d ^ 2
        * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (hn1)) (H2)) (H3)) (pow_ne_zero _ H4)) (hn2)) (hn3)
  have hn5 : p + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn6 : b ^ 2 * (-(variableC ^ 2 * d)) * (p + 1) * (p + 2) * (d + (-(variableC ^ 2 * d)) * x ^ 2) ≠ 0 := by
    rw [show b ^ 2 * (-(variableC ^ 2 * d)) * (p + 1) * (p + 2) * (d + (-(variableC ^ 2 * d)) * x ^ 2) = (p + 1)
        * (p + 2) * b ^ 2 * variableC ^ 2 * d ^ 2 * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (hn5))
        (pow_ne_zero _ H2)) (pow_ne_zero _ H3)) (pow_ne_zero _ H4)) (hn2)) (hn3)
  have hn7 : b ^ 2 * (p + 1) * (p + 2) ≠ 0 := by
    rw [show b ^ 2 * (p + 1) * (p + 2) = (p + 1) * (p + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn5)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨H6, hp2.1⟩, H8⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn4⟩, ⟨H6, hp2.1⟩, hn6⟩, hn7⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl, fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl⟩, ?_⟩
  have hn8 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  have hn9 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn10 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(variableC ^ 2 * d)) * x ^ 2 = (-1) * d * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn2)) (hn3)
  have hn11 : p + 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D3 at *
  generalize eD4 : p + 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01.HoldsForAllExponents .real
    := rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01.HoldsForAllExponents
    .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction.conditions rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction.body
        rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction.result rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 2) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 2 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn3 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn4 : b * variableC * d * (p + 1) * (d + (-(variableC ^ 2 * d)) * x ^ 2) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) * (d + (-(variableC ^ 2 * d)) * x ^ 2) = (-1) * (p + 1) * b * variableC * d ^ 2
        * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (hn1)) (H2)) (H3)) (pow_ne_zero _ H4)) (hn2)) (hn3)
  have hn5 : p + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn6 : b ^ 2 * (-(variableC ^ 2 * d)) * (p + 1) * (p + 2) * (d + (-(variableC ^ 2 * d)) * x ^ 2) ≠ 0 := by
    rw [show b ^ 2 * (-(variableC ^ 2 * d)) * (p + 1) * (p + 2) * (d + (-(variableC ^ 2 * d)) * x ^ 2) = (p + 1)
        * (p + 2) * b ^ 2 * variableC ^ 2 * d ^ 2 * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (hn5))
        (pow_ne_zero _ H2)) (pow_ne_zero _ H3)) (pow_ne_zero _ H4)) (hn2)) (hn3)
  have hn7 : b ^ 2 * (p + 1) * (p + 2) ≠ 0 := by
    rw [show b ^ 2 * (p + 1) * (p + 2) = (p + 1) * (p + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn5)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨H6, hp2.1⟩, H8⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn4⟩, ⟨H6, hp2.1⟩, hn6⟩, hn7⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl, fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl⟩, ?_⟩
  have hn8 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  have hn9 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn10 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(variableC ^ 2 * d)) * x ^ 2 = (-1) * d * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn2)) (hn3)
  have hn11 : p + 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D3 at *
  generalize eD4 : p + 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction_holds_real : rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction.HoldsForAllExponents .real :=
    rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction_holds_complex : rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction_holds_of_laws InterpretationLaws.complex .complex .complex

end

end OSR.Rubi
