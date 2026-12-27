module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules083To096WithPowersOfLinearInArccothOrArctanh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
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

/-- integration.rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:101"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "p")) (.pow (.app2 .mul (.var "c") (.var "m")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0)]
  priority := 9932
  description := "RUBI 7.3.1 #101"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:101" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#101"

/-- integration.rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:81"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "p")) (.pow (.app2 .mul (.var "c") (.var "m")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0)]
  priority := 10130
  description := "RUBI 7.3.4 #81"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:81" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#81"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : env "c" ^ 2 * env "d" * env "m" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m"))
      (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hmgt : 1 < env "m" := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    at hW'
  obtain ⟨⟨hcz, hd⟩, hm0⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hj : 2 ≤ j := by
    have : (1 : ℝ) < j := hm ▸ hmgt
    exact_mod_cast (show (1 : ℤ) < j by exact_mod_cast this)
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hp ▸ hpos
    exact_mod_cast this
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hj1' : ¬ j < 1 := by omega
  have hj2 : ¬ j - 2 < 0 := by omega
  have hj2' : ¬ j < 2 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have em2 : intValue? (env "m" + -2) = some (j - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.body →
      0 < env "d" + env "e" * w ^ 2 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hj0, hk0] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨?_, h1, h2⟩
    have hs : Real.sqrt (env "d" + env "e" * w ^ 2) ≠ 0 := by tauto
    exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs))
  obtain ⟨hD0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hj1, hk1, hB.1.le,
        hB.1.ne', hB.2.1, hB.2.2]
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, em2, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hj2, hk0, hB.1.le,
        hB.1.ne', hB.2.1, hB.2.2]
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hcz, hd,
      hm0, hj1, hk0, hB.1.le, hB.2.1, hB.2.2]
  · simp only [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (j - 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
        (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (j - 2) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
        (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, em2, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => -env "f" * (env "f" * w) ^ (j - 1) * Real.sqrt (env "d" + env "e" * w ^ 2) *
            (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k *
            (env "c" ^ 2 * env "d" * env "m")⁻¹ +
          env "b" * env "f" * env "p" * (env "c" * env "m")⁻¹ * Φ "I1" w +
          env "f" ^ 2 * (env "m" - 1) * (env "c" ^ 2 * env "m")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.body =
        (env "f" * t) ^ j * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
          (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Section07_03.hasDerivAt_artanh_mul hc1 hc2).const_mul (env "b")).const_add (env "a")
    have hF1 := (hasDerivAt_zpow (j - 1) _ (Or.inr (by omega))).comp t
      ((hasDerivAt_id' t).const_mul (env "f"))
    have hS := (Real.hasDerivAt_sqrt hD0.ne').comp t (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hP := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((((hF1.const_mul (-env "f")).mul hS).mul hP).mul_const _).add
      (hΦ1'.const_mul _) |>.add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply]
    have h2 : (env "f" * t) ^ j = (env "f" * t) ^ (j - 2) * (env "f" * t) ^ 2 := by
      have := Toolkit.real_zpow_add_natCast (env "f" * t) (j - 2) 2 (by omega)
      rwa [show j - 2 + ((2 : ℕ) : ℤ) = j by push_cast; ring] at this
    have h1 : (env "f" * t) ^ (j - 1) = (env "f" * t) ^ (j - 2) * (env "f" * t) := by
      have := Toolkit.real_zpow_add_natCast (env "f" * t) (j - 2) 1 (by omega)
      rwa [show j - 2 + ((1 : ℕ) : ℤ) = j - 1 by push_cast; ring, pow_one] at this
    have h0 : (env "f" * t) ^ (j - 1 - 1) = (env "f" * t) ^ (j - 2) := by
      rw [show j - 1 - 1 = j - 2 by ring]
    have hAk : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      have := Toolkit.real_zpow_add_natCast (env "a" + env "b" * Real.artanh (env "c" * t)) (k - 1) 1
        (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [h0, h2, h1, hAk]
    have hjr : ((j - 1 : ℤ) : ℝ) = env "m" - 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "p" := hp.symm
    rw [hjr, hkr]
    have hD := Section07_03.one_sub_mul_sq_ne_zero hc1 hc2
    have hD' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD
    have hS2 : Real.sqrt (env "d" + env "e" * t ^ 2) ^ 2 = env "d" + env "e" * t ^ 2 :=
      Real.sq_sqrt hD0.le
    have hS0 : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hD0).ne'
    generalize (env "f" * t) ^ (j - 2) = P at *
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) = R at *
    generalize env "a" + env "b" * Real.artanh (env "c" * t) = T at *
    generalize Real.sqrt (env "d" + env "e" * t ^ 2) = S at *
    rw [he'] at hS2 ⊢
    field_simp
    linear_combination (-P * R * env "f" ^ 2 * (-T * env "c" ^ 2 * env "m" * t ^ 2 +
      T * env "c" ^ 2 * t ^ 2 + T * env "m" - T + env "b" * env "c" * env "p" * t)) * hS2

theorem rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionNondegenerate.conditions rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionNondegenerate.body
    rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionNondegenerate.result rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionNondegenerate.integrals
  exact rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #101: splitting into two integrals. -/
theorem rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, ho1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne_zero_of_root_ne_zero hbd.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbd.self_of_nhds hbeu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z2 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z2 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts : rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01, rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01, rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01, rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction_holds_complex : rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction, rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction_holds_real : rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction, rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction_holds_real_integer_exponents : rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int 0))]
    (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction, rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents
