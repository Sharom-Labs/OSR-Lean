module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules068To075WithPowersOfXAndQuadraticBinomialByReduction
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:82"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int 4) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0)]
  priority := 15214
  description := "RUBI 7.3.1 #82"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:82" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#82"

/-- integration.rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int 4) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0)]
  priority := 15403
  description := "RUBI 7.3.4 #62"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:62" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#62"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : env "b" ^ 2 * (env "p" + 1) * (env "p" + 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p")
      (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0)) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hpneg : env "p" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    at hW'
  obtain ⟨⟨hb, hp1⟩, hp2⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hl : l < -1 := by rw [hp] at hpneg; exact_mod_cast hpneg
  have hl0 : l < 0 := by omega
  have ep1 : intValue? (env "p" + 1) = some (l + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have ep2 : intValue? (env "p" + 2) = some (l + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧
        env "a" + env "b" * Real.artanh (w⁻¹ * (env "c")⁻¹) ≠ 0 ∧
        (¬ env "c" = 0 ∧ ¬ w = 0) ∧ (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hl0] at h
    tauto
  obtain ⟨hD0, hA0, ⟨hcz, ht0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hd : env "d" ≠ 0 := by
    intro h; apply hD0; rw [he', h]; ring
  have he : env "e" ≠ 0 := by rw [he']; simp [hcz, hd]
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  have hA0' : env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ ≠ 0 := by rw [mul_inv_rev]; exact hA0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, ep2, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hB.1, hB.2.1, hB.2.2.1.1, hB.2.2.1.2,
      hB.2.2.2.1, hB.2.2.2.2]
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, ep1, ep2, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hcz,
      hd, he, hp1, hp2, hB.1, hB.2.1, hB.2.2.1.2, hB.2.2.2.1, hB.2.2.2.2]
  · simp only [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t *
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l + 2) *
        ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, ep2, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => w * (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ (l + 1) *
            (env "b" * env "c" * env "d" * (env "p" + 1) * (env "d" + env "e" * w ^ 2))⁻¹ +
          (1 + env "c" ^ 2 * w ^ 2) * (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ (l + 2) *
            (env "b" ^ 2 * env "e" * (env "p" + 1) * (env "p" + 2) *
              (env "d" + env "e" * w ^ 2))⁻¹ +
          4 * (env "b" ^ 2 * (env "p" + 1) * (env "p" + 2))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, ep1, ep2, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.body =
        t * (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l *
          ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹ := by
      simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Section07_03.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hP1 := (hasDerivAt_zpow (l + 1) _ (Or.inl hA0')).comp t hA
    have hP2 := (hasDerivAt_zpow (l + 2) _ (Or.inl hA0')).comp t hA
    have hk1 : env "b" * env "c" * env "d" * (env "p" + 1) * (env "d" + env "e" * t ^ 2) ≠ 0 := by
      simp [hb, hcz, hd, hp1, hD0]
    have hk2 : env "b" ^ 2 * env "e" * (env "p" + 1) * (env "p" + 2) *
        (env "d" + env "e" * t ^ 2) ≠ 0 := by
      simp [hb, he, hp1, hp2, hD0]
    have hI1 := ((Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t).const_mul
      (env "b" * env "c" * env "d" * (env "p" + 1))).inv (by simpa [mul_assoc] using hk1)
    have hI2 := ((Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t).const_mul
      (env "b" ^ 2 * env "e" * (env "p" + 1) * (env "p" + 2))).inv (by simpa [mul_assoc] using hk2)
    refine (((((hasDerivAt_id' t).mul hP1).mul hI1).add
      (((Toolkit.hasDerivAt_real_even_quadratic 1 (env "c" ^ 2) t).mul hP2).mul hI2)).add
      (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, add_sub_cancel_right]
    have a1 : (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l + 1) =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) := zpow_add_one₀ hA0' l
    have a2 : (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l + 2) =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ 2 := by
      rw [zpow_add₀ hA0']; norm_cast
    have a3 : (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (l + 2 - 1) =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) := by
      rw [show l + 2 - 1 = l + 1 by ring, a1]
    rw [a3, a2, a1]
    have hl1r : ((l + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    have hl2r : ((l + 2 : ℤ) : ℝ) = env "p" + 2 := by rw [hp]; push_cast; ring
    rw [hl1r, hl2r]
    have hD := Section07_03.one_sub_mul_sq_ne_zero_of_inv_lt_one hct h1 h2
    have hD' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD
    have hdenD : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ l = R
    generalize env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ = T
    rw [hdenD, he']
    field_simp
    ring

theorem rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate.conditions rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate.body
    rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate.result rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate.integrals
  exact rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #82: raising `p` by 2. -/
theorem rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (((¬b = 0 ∧ ¬c = 0) ∧ ¬d = 0) ∧ ¬p + 1 = 0) ∧ ¬d + (-(c ^ 2 * d)) * x ^
    2 = 0 ∨ P.powDefined (b * c * d * (p + 1) * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbd1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, (((¬b ^ 2 = 0 ∧ ¬(-(c ^ 2 * d)) = 0) ∧ ¬p + 1 = 0) ∧ ¬p + 2 = 0) ∧ ¬d +
    (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined (b ^ 2 * (-(c ^ 2 * d)) * (p + 1) * (p + 2) *
    (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbd1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind)))).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p * (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 2) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p * (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 2) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W3 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz5
  grind

theorem rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts : rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01, rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01, rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01, rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction_holds_complex : rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction, rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction_holds_real : rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction, rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction_holds_real_integer_exponents : rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction, rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h1 := h (.ne (.var "p") (.int (-2))) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents
