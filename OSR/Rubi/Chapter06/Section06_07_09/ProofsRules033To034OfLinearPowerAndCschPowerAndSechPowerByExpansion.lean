module

public import OSR.Calculus
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Semantics
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9917
  description := "RUBI 6.7.9 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:33" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#33"

/-- integration.rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.pow (.app1 .sech (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 9918
  description := "RUBI 6.7.9 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:34" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#34"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.conditions rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.body
    rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.result rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.sinh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        RealFunctions.csch, RealFunctions.sech] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, en1, hm0, hq0, Toolkit.intValue_real_neg_one, RealFunctions.csch, RealFunctions.sech, huw]
          at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, hkk, RealFunctions.csch, RealFunctions.sech]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, en1, Toolkit.intValue_real_neg_one, RealFunctions.csch, RealFunctions.sech]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.sinh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule033LinearPowerTimesSechPowerTimesCschPowerOverLinearInSinhExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, RealFunctions.csch, RealFunctions.sech]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have eB : ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k) =
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.sinh (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (q) = QA
    generalize ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsz : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    generalize hE : env "a" + env "b" * Real.sinh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.conditions rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.body
    rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.result rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hqpos : 0 < q := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "p" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkq] at h'
    exact_mod_cast h'
  have hkpos : 0 < k := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkk] at h'
    exact_mod_cast h'
  have hm0 : ¬ m < 0 := by omega
  have hq0 : ¬ q < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hq1' : ¬ q + 1 < 0 := by omega
  have hk1' : ¬ k + 1 < 0 := by omega
  have ep1 : intValue? (env "p" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ep1' : intValue? (env "p" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have en1' : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.body → env "c" +
      env "d" * w ≠ 0 ∧ env "a" + env "b" * Real.cosh (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, hm0, hq0, hk0, Toolkit.intValue_real_neg_one,
        RealFunctions.csch, RealFunctions.sech] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨huw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, hkq, hkk, en1, hm0, hk0, hk1, Toolkit.intValue_real_neg_one, RealFunctions.csch, RealFunctions.sech,
          huw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, hkk, RealFunctions.csch, RealFunctions.sech]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, hkq, en1, Toolkit.intValue_real_neg_one, RealFunctions.csch, RealFunctions.sech]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.result) = fun w => (env "a")⁻¹ * Φ "I1" w +
            -(env "b" * (env "a")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ q *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ k *
        (env "a" + env "b" * Real.cosh (env "c" + env "d" * t))⁻¹ := by
      simp [rubi06_07_09Rule034LinearPowerTimesCschPowerTimesSechPowerOverLinearInCoshExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkk, Toolkit.intValue_real_neg_one, RealFunctions.csch, RealFunctions.sech]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hut, hDt⟩ := hD t hF.self_of_nhds
    have eB : ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k) =
        ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k - 1) *
        ((Real.cosh (env "c" + env "d" * t))⁻¹) := by
      have := Toolkit.zpow_add_natCast_of_nonneg ((Real.cosh (env "c" + env "d" * t))⁻¹) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [eB]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize ((Real.sinh (env "c" + env "d" * t))⁻¹) ^ (q) = QA
    generalize ((Real.cosh (env "c" + env "d" * t))⁻¹) ^ (k - 1) = QB
    have hcz : Real.cosh (env "c" + env "d" * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsz : Real.sinh (env "c" + env "d" * t) ≠ 0 := fun h => hut (Real.sinh_eq_zero.mp h)
    generalize hE : env "a" + env "b" * Real.cosh (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

end

end OSR.Rubi
