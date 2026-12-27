module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules057To067WithPowersOfLinearInArccothOrArctanh
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Rubi.Chapter07.Section07_03_04.Lemmas.InverseBounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionFormula -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:70"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15202
  description := "RUBI 7.3.1 #70"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:70" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#70"

/-- integration.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:73"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10019
  description := "RUBI 7.3.1 #73"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:73" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#73"

/-- integration.rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15221
  description := "RUBI 7.3.4 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:50" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#50"

/-- integration.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10121
  description := "RUBI 7.3.4 #53"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:53" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#53"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "d" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p")
      (.int 1))) (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hb, hd⟩, hp1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.body →
      (¬ w = 0 ∧ ¬ env "d" + env "e" * w ^ 2 = 0) ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    have hk0 : ¬ k < 0 := by omega
    tauto
  have hlin : ∀ w, -1 < env "c" * w → env "c" * w < 1 → 1 + env "c" * w ≠ 0 := by
    intro w h1 h2; linarith
  obtain ⟨⟨ht0, hD0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hl := hlin w hb.2.1 hb.2.2
    simp [Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, hb.1.1, hl, hb.2.1, hb.2.2]
    all_goals first | done | (intro h; exfalso; omega)
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one, hd, hb, hp1,
      hB.2.1, hB.2.2]
    all_goals first | done | (intro h; exfalso; omega)
  · simp only [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
        (t * (1 + env "c" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => (env "a" + env "b" * Real.artanh (env "c" * w)) ^ (k + 1) *
            (env "b" * env "d" * (env "p" + 1))⁻¹ + (env "d")⁻¹ * Φ "I1" w := by
      funext w; simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.body =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
          (t * (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Section07_03.hasDerivAt_artanh_mul hc1 hc2).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))).comp t hA
    refine ((hP.mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hk1]
    have hD := Section07_03.one_sub_mul_sq_ne_zero hc1 hc2
    have hl := hlin t hc1 hc2
    have hl2 : 1 - env "c" * t ≠ 0 := by intro h; linarith
    have hfac : 1 - env "c" ^ 2 * t ^ 2 = (1 - env "c" * t) * (1 + env "c" * t) := by ring
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = P
    have hden : env "d" + env "e" * t ^ 2 = env "d" * ((1 - env "c" * t) * (1 + env "c" * t)) := by
      rw [he']; ring
    rw [hden, hfac]
    field_simp
    ring

theorem rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionNondegenerate.conditions rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionNondegenerate.body
    rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionNondegenerate.result rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionNondegenerate.integrals
  exact rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "e" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p")
      (.int 1))) (.int 0)) (by simp [rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate])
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
    simp [rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (¬ env "c" = 0 ∧ ¬ w = 0) ∧ (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    have hk0 : ¬ k < 0 := by omega
    tauto
  have hlin : ∀ w, ¬ env "c" = 0 ∧ ¬ w = 0 → -1 < w⁻¹ * (env "c")⁻¹ → w⁻¹ * (env "c")⁻¹ < 1 →
      1 + -(env "c" * w) ≠ 0 := by
    intro w hcw h1 h2 h
    have hb := Section07_03_04.ne_one_and_ne_neg_one_of_inv_bounds (y := env "c" * w) (by rwa [mul_inv_rev]) (by rwa [mul_inv_rev])
    exact hb.1 (by linarith)
  obtain ⟨hD0, ⟨-, ht0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    have hl := hlin w hb.2.1 hb.2.2.1 hb.2.2.2
    simp [Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, hb.2.1.1, hb.2.1.2, hb.2.2.1, hb.2.2.2]
    exact ⟨fun h => absurd h (by omega), hl⟩
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one, hcz, hd, hb,
      he, hp1, hB.2.1.2, hB.2.2.1, hB.2.2.2]
    all_goals first | done | (intro h; exfalso; omega)
  · simp only [rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k *
        (1 - env "c" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring_nf
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ (k + 1) *
            (env "b" * env "e" * (env "p" + 1))⁻¹ + (env "c" * env "d")⁻¹ * Φ "I1" w := by
      funext w; simp [rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.body =
        t * (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k *
          (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Section07_03.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))).comp t hA
    refine ((hP.mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hk1]
    have hD := Section07_03.one_sub_mul_sq_ne_zero_of_inv_lt_one hct h1 h2
    have hl := hlin t ⟨hcz, ht0⟩ hc1 hc2
    have hl' : 1 - env "c" * t ≠ 0 := by intro h; apply hl; linear_combination h
    have hl2 : 1 + env "c" * t ≠ 0 := fun h => (Section07_03_04.ne_one_and_ne_neg_one_of_inv_bounds h1 h2).2 (by linarith)
    have hfac : 1 - env "c" ^ 2 * t ^ 2 = (1 - env "c" * t) * (1 + env "c" * t) := by ring
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k = P
    have hden : env "d" + env "e" * t ^ 2 = env "d" * ((1 - env "c" * t) * (1 + env "c" * t)) := by
      rw [he']; ring
    rw [hden, he', hfac]
    field_simp
    ring

theorem rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionNondegenerate.conditions rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionNondegenerate.body
    rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionNondegenerate.result rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionNondegenerate.integrals
  exact rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #73: rewriting as another integral. -/
theorem rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ho1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬1 + c * x = 0 ∨ P.powDefined (x * (1 + c * x)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbai] with x hba hbb hbc hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + 1) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p * (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbai hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

theorem rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01, rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01, rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01, rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction_holds_complex : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction, rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction_holds_real : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction, rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction_holds_real_integer_exponents : rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction, rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule061PowerOfLinearInArctanhOverProductOfXAndQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.conditions rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.body rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.result rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H3)) (H5)) (hn1)
  refine ⟨⟨H7, hp1.1⟩, ⟨⟨⟨⟨H7, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H7 rfl⟩, ?_⟩
  have hn3 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn4 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn5 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (hn4)
  have hn6 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_real : rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.HoldsForAllExponents .real := rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_complex : rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule059XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
