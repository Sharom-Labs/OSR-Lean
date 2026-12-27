module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules045To056WithPowersOfQuadraticBinomial
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "d") (.pow (.var "f") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0)]
  priority := 15213
  description := "RUBI 7.3.1 #68"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:68" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#68"

/-- integration.rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10018
  description := "RUBI 7.3.1 #69"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:69" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#69"

/-- integration.rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "d") (.pow (.var "f") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0)]
  priority := 15402
  description := "RUBI 7.3.4 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:48" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#48"

/-- integration.rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10120
  description := "RUBI 7.3.4 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:49" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#49"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "e" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p")
      (.int 1))) (.int 0)) (by simp [rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hb, he⟩, hp1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  have hcz : env "c" ≠ 0 := by rintro h; apply he; rw [he', h]; ring
  have hd : env "d" ≠ 0 := by rintro h; apply he; rw [he', h]; ring
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    have hk0 : ¬ k < 0 := by omega
    tauto
  have hlin : ∀ w, -1 < env "c" * w → env "c" * w < 1 → 1 + -(env "c" * w) ≠ 0 := by
    intro w h1 h2; linarith
  obtain ⟨hD0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hl := hlin w hb.2.1 hb.2.2
    simp [Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, hb.2.1, hb.2.2]
    exact ⟨fun h => absurd h (by omega), hl⟩
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one, hcz, hd, hb,
      he, hp1, hB.2.1, hB.2.2]
    all_goals first | done | (intro h; exfalso; omega)
  · simp only [rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
        (1 - env "c" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring_nf
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => (env "a" + env "b" * Real.artanh (env "c" * w)) ^ (k + 1) *
            (env "b" * env "e" * (env "p" + 1))⁻¹ + (env "c" * env "d")⁻¹ * Φ "I1" w := by
      funext w; simp [rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.body =
        t * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
          (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Section07_03.hasDerivAt_artanh_mul hc1 hc2).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))).comp t hA
    refine ((hP.mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hk1]
    have hD := Section07_03.one_sub_mul_sq_ne_zero hc1 hc2
    have hl := hlin t hc1 hc2
    have hl' : 1 - env "c" * t ≠ 0 := by intro h; apply hl; linear_combination h
    have hl2 : 1 + env "c" * t ≠ 0 := by intro h; linarith
    have hfac : 1 - env "c" ^ 2 * t ^ 2 = (1 - env "c" * t) * (1 + env "c" * t) := by ring
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = P
    have hden : env "d" + env "e" * t ^ 2 = env "d" * ((1 - env "c" * t) * (1 + env "c" * t)) := by
      rw [he']; ring
    rw [hden, he', hfac]
    field_simp
    ring

theorem rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionNondegenerate.conditions rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionNondegenerate.body
    rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionNondegenerate.result rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionNondegenerate.integrals
  exact rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hmlt : env "m" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hpgt : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hj : j < -1 := by
    have : (j : ℝ) < -1 := hm ▸ hmlt
    exact_mod_cast this
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hp ▸ hpgt
    exact_mod_cast this
  have em : intValue? (env "m" + 2) = some (j + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hjn : j < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.body →
      env "f" * w ≠ 0 ∧ env "d" + env "e" * w ^ 2 ≠ 0 := by
    intro w h
    simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hjn] at h
    refine ⟨mul_ne_zero ?_ ?_, ?_⟩ <;> tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, hk0]
      tauto
    · filter_upwards [hF] with w hw
      simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at hw
      simp [Defined, eval, FieldInterpretation.real, hkp, em, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk0]
      tauto
  · have hf0 : env "f" ≠ 0 := left_ne_zero_of_mul (hBody t hF.self_of_nhds).1
    filter_upwards with w
    simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hd, hf0]
  · simp only [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hft, hD0⟩ := hBody t hF.self_of_nhds
    have hf0 : env "f" ≠ 0 := left_ne_zero_of_mul hft
    have ht0 : t ≠ 0 := right_ne_zero_of_mul hft
    set A := eval FieldInterpretation.real (Function.update env "x" t)
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
        (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) with hA
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ j * A) t := by
      convert hΦ1 using 1
      simp [hA, eval, FieldInterpretation.real, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (j + 2) * A *
        (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [hA, eval, FieldInterpretation.real, em, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.result) =
        fun w => (env "d")⁻¹ * Φ "I1" w +
          -env "e" * (env "d" * env "f" ^ 2)⁻¹ * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.body =
        (env "f" * t) ^ j * A * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, hA, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    rw [zpow_add₀ hft]
    generalize (env "f" * t) ^ j = P
    field_simp
    ring

theorem rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate.conditions rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate.body
    rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate.result rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate.integrals
  exact rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #68: splitting into two integrals. -/
theorem rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbci hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) (m + 2) = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz6 : a + b * z1 = z6 at *
  generalize hz7 : d + e * t ^ 2 = z7 at *
  field_simp
  subst hz6 hz7
  grind

theorem rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts : rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01, rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_real : rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01, rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01, rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_complex : rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion, rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_real : rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion, rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_real_integer_exponents : rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion, rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule056XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents
