module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules045To056WithPowersOfQuadraticBinomial
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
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

/-- integration.rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "e") (.int 0)]
  priority := 10016
  description := "RUBI 7.3.1 #65"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:65" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#65"

/-- integration.rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "e") (.int 0)]
  priority := 15225
  description := "RUBI 7.3.1 #66"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:66" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#66"

/-- integration.rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "e") (.int 0)]
  priority := 10118
  description := "RUBI 7.3.4 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:45" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#45"

/-- integration.rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "e") (.int 0)]
  priority := 15424
  description := "RUBI 7.3.4 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:46" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#46"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section07_03_04.zpow_add_two_of_nonneg (A : ℝ) (j : ℤ) (h : 0 ≤ j) : A ^ (j + 2) = A ^ j * A ^ 2 := by
  lift j to ℕ using h
  rw [show ((j : ℤ) + 2) = ((j + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
    pow_add]

theorem rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hmgt : 1 < env "m" := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hpgt : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hj : 2 ≤ j := by
    have : (1 : ℝ) < j := hm ▸ hmgt
    exact_mod_cast (show (1 : ℤ) < j by exact_mod_cast this)
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hp ▸ hpgt
    exact_mod_cast this
  have em : intValue? (env "m" + -2) = some (j - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have em' : intValue? (env "m" - 2) = some (j - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have em'' : intValue? (-2 + env "m") = some (j - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hj0 : ¬ j < 0 := by omega
  have hj2 : ¬ j < 2 := by omega
  have hj2' : ¬ j - 2 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 := by
    intro w h
    simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at hw
      simp [Defined, eval, FieldInterpretation.real, hkp, em, hj2', hk0]
      tauto
    · filter_upwards [hF] with w hw
      simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at hw
      simp [Defined, eval, FieldInterpretation.real, hkp, em, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hj2', hk0]
      tauto
  · filter_upwards with w
    simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, he]
  · simp only [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hD0 := hD t hF.self_of_nhds
    set A := eval FieldInterpretation.real (Function.update env "x" t)
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
        (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) with hA
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (j - 2) * A) t := by
      convert hΦ1 using 1
      simp [hA, eval, FieldInterpretation.real, em, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (j - 2) * A *
        (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [hA, eval, FieldInterpretation.real, em, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.result) =
        fun w => env "f" ^ 2 * (env "e")⁻¹ * Φ "I1" w +
          -env "d" * env "f" ^ 2 * (env "e")⁻¹ * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.body =
        (env "f" * t) ^ j * A * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, hA, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hjj : (env "f" * t) ^ j = (env "f" * t) ^ (j - 2) * (env "f" * t) ^ 2 := by
      have := Section07_03_04.zpow_add_two_of_nonneg (env "f" * t) (j - 2) (by omega)
      rwa [sub_add_cancel] at this
    rw [hjj]
    generalize (env "f" * t) ^ (j - 2) = P
    field_simp
    ring

theorem rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopyNondegenerate.conditions rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopyNondegenerate.body
    rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopyNondegenerate.result rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopyNondegenerate.integrals
  exact rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hmgt : 1 < env "m" := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hpgt : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hj : 2 ≤ j := by
    have : (1 : ℝ) < j := hm ▸ hmgt
    exact_mod_cast (show (1 : ℤ) < j by exact_mod_cast this)
  have hk : 0 < k := by
    have : (0 : ℝ) < k := hp ▸ hpgt
    exact_mod_cast this
  have em : intValue? (env "m" + -2) = some (j - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have em' : intValue? (env "m" - 2) = some (j - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have em'' : intValue? (-2 + env "m") = some (j - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hj0 : ¬ j < 0 := by omega
  have hj2 : ¬ j < 2 := by omega
  have hj2' : ¬ j - 2 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 := by
    intro w h
    simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at hw
      simp [Defined, eval, FieldInterpretation.real, hkp, em, Toolkit.intValue_real_neg_one, hj2', hk0]
      tauto
    · filter_upwards [hF] with w hw
      simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at hw
      simp [Defined, eval, FieldInterpretation.real, hkp, em, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hj2', hk0]
      tauto
  · filter_upwards with w
    simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, he]
  · simp only [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hD0 := hD t hF.self_of_nhds
    set A := eval FieldInterpretation.real (Function.update env "x" t)
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
        (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) with hA
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (j - 2) * A) t := by
      convert hΦ1 using 1
      simp [hA, eval, FieldInterpretation.real, em, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (j - 2) * A *
        (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [hA, eval, FieldInterpretation.real, em, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.result) =
        fun w => env "f" ^ 2 * (env "e")⁻¹ * Φ "I1" w +
          -env "d" * env "f" ^ 2 * (env "e")⁻¹ * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.body =
        (env "f" * t) ^ j * A * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, hA, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hjj : (env "f" * t) ^ j = (env "f" * t) ^ (j - 2) * (env "f" * t) ^ 2 := by
      have := Section07_03_04.zpow_add_two_of_nonneg (env "f" * t) (j - 2) (by omega)
      rwa [sub_add_cancel] at this
    rw [hjj]
    generalize (env "f" * t) ^ (j - 2) = P
    field_simp
    ring

theorem rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate.conditions rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate.body
    rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate.result rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionNondegenerate.integrals
  exact rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.3.1 #65: splitting into two integrals. -/
theorem rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : d + e * t ^ 2 = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts : rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 7.3.1 #66: splitting into two integrals. -/
theorem rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbci hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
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

theorem rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts : rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01, rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_real : rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01, rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01, rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01, rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_real : rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01, rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01, rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopy_holds_complex : rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopy, rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopy_holds_real : rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopy, rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopy_holds_real_integer_exponents : rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionListCopy, rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_complex : rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion, rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_real : rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion, rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion_holds_real_integer_exponents : rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion, rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents
