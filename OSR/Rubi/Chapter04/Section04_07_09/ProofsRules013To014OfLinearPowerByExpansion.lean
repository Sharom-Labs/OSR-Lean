module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules001To018OfLinearPowerByExpansion
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

/-- integration.rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9526
  description := "RUBI 4.7.9 #13"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:13" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#13"

theorem rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.conditions rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.body
    rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.result rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hkne : k ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, (intValue?_eq_some_iff _ _).1 hkk, hz] at h
  have hka : k < 1 → k < 0 := by omega
  have hkb : k + -1 < 0 → k < 0 := by omega
  have hkc : k + 1 < 0 → k < 0 := by omega
  have hkd : k ≤ 0 → k < 0 := by omega
  have hke : k < -1 → k < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.body →
      Real.cos (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
      (k < 0 → Real.tan (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hcw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hcw] at hDw ⊢
      try tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hcw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, hcw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.cos (env "c" + env "d" * t))⁻¹ * (Real.tan (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, RealFunctions.sec]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.cos (env "c" + env "d" * t))⁻¹ * (Real.tan (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, RealFunctions.sec]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.tan (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hct, hDt, -, hkt⟩ := hD t hF.self_of_nhds
    have ek : (Real.tan (env "c" + env "d" * t)) ^ k =
        (Real.tan (env "c" + env "d" * t)) ^ (k - 1) * (Real.tan (env "c" + env "d" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Real.tan (env "c" + env "d" * t)) (k - 1) 1
        (by by_cases h : k < 0; exacts [Or.inl (hkt h), Or.inr (by omega)])
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.tan (env "c" + env "d" * t)) ^ (k - 1) = Q1
    simp only [Real.tan_eq_sin_div_cos]
    generalize hE : env "a" + env "b" * Real.sin (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

/-- integration.rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 10610
  description := "RUBI 4.7.9 #14"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:14" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#14"

theorem rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.conditions rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.body
    rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.result rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hl : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hkne : k ≠ 0 := by
    intro hz
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, (intValue?_eq_some_iff _ _).1 hkk, hz] at h
  have hka : k < 1 → k < 0 := by omega
  have hkb : k + -1 < 0 → k < 0 := by omega
  have hkc : k + 1 < 0 → k < 0 := by omega
  have hkd : k ≤ 0 → k < 0 := by omega
  have hke : k < -1 → k < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" + env "b" *
      Real.cos (env "c" + env "d" * w) ≠ 0 ∧
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
      (k < 0 → Real.cot (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, hsw] at hDw ⊢
      try tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hsw, hDw⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, hsw] at hDw ⊢
      try tauto
  · filter_upwards with w
    simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ m *
        (Real.sin (env "c" + env "d" * t))⁻¹ * (Real.cot (env "c" + env "d" * t)) ^ (k - 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "e" + env "f" * t) ^ m *
        (Real.sin (env "c" + env "d" * t))⁻¹ * (Real.cot (env "c" + env "d" * t)) ^ (k - 1) *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, en1, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w +
            -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate.body =
        (env "e" + env "f" * t) ^ m * (Real.cot (env "c" + env "d" * t)) ^ k *
        (env "a" + env "b" * Real.cos (env "c" + env "d" * t))⁻¹ := by
      simp [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hst, hDt, -, hkt⟩ := hD t hF.self_of_nhds
    have ek : (Real.cot (env "c" + env "d" * t)) ^ k =
        (Real.cot (env "c" + env "d" * t)) ^ (k - 1) * (Real.cot (env "c" + env "d" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Real.cot (env "c" + env "d" * t)) (k - 1) 1
        (by by_cases h : k < 0; exacts [Or.inl (hkt h), Or.inr (by omega)])
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
    rw [ek]
    generalize (env "e" + env "f" * t) ^ m = Q
    generalize (Real.cot (env "c" + env "d" * t)) ^ (k - 1) = Q1
    simp only [Real.cot_eq_cos_div_sin]
    generalize hE : env "a" + env "b" * Real.cos (env "c" + env "d" * t) = Dz at hDt ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy.conditions rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy.body rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy.result rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  have H4 := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp3 := L.shift (v := I.tan (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.tan (c + d * x)) n * (I.tan (c + d * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, and_true]
  refine ⟨⟨⟨⟨H5, (L.fn.sec_of _ (L.fn.tan_ne _ H6))⟩, H6, hp3.1⟩, ⟨⟨H5, (L.fn.sec_of _ (L.fn.tan_ne _ H6))⟩, H6, hp3.1⟩, H8⟩, ⟨H4, H4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (e + f * x) m * P.pow (I.tan (c + d * x)) n)) / (I.tan (c + d * x) * (a + b * I.sin (c + d * x)))) (L.fn.tan_eq_sin_mul_sec (c + d * x)) ?_
  have hx1 : I.tan (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.tan (c + d * x) = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  generalize P.pow X1 n = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize I.fn .sec (c + d * x) = X5 at *
  generalize eD1 : a + b * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_real : rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .real := rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_complex : rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_09Rule013LinearPowerTimesTanPowerOverLinearInSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy.conditions rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy.body rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy.result rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  have H4 := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp3 := L.shift (v := I.fn .cot (c + d * x)) (e := n + -1 * 1) (r := P.pow (I.fn .cot (c + d * x)) n * (I.fn .cot (c + d * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, and_true]
  refine ⟨⟨⟨⟨H5, (L.fn.csc_of _ (L.fn.cot_ne _ H6))⟩, H6, hp3.1⟩, ⟨⟨H5, (L.fn.csc_of _ (L.fn.cot_ne _ H6))⟩, H6, hp3.1⟩, H8⟩, ⟨H4, H4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.fn .cot (c + d * x)) n * P.pow (e + f * x) m)) / (I.fn .cot (c + d * x) * (a + b * I.cos (c + d * x)))) (L.fn.cot_csc (c + d * x)) ?_
  have hx1 : I.fn .cot (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.fn .cot (c + d * x) = X1 at *
  generalize P.pow (e + f * x) m = X2 at *
  generalize P.pow X1 n = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize I.fn .csc (c + d * x) = X5 at *
  generalize eD1 : a + b * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy_holds_real : rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .real := rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy_holds_complex : rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_09Rule014LinearPowerTimesCotPowerOverLinearInCosExpansionListCopy_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
