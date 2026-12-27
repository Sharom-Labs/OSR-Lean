module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))),
    ("I2", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1))))),
    ("I3", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .gt (.int (-1)) (.var "m"),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 12747
  description := "RUBI 4.1.5 #38"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:38" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#38"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.conditions rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body
    rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.result rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hk2 : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkkm] at h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkn] at h
  have emp2 : intValue? (env "m" + 2) = some (km + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm]; push_cast; ring)
  have emp1 : intValue? (env "m" + 1) = some (km + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm]; push_cast; ring)
  have enp1 : intValue? (env "n" + 1) = some (kn + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkn]; push_cast; ring)
  have enp2 : intValue? (env "n" + 2) = some (kn + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkn]; push_cast; ring)
  have ho0 : km + 2 < 0 → km < 0 := by omega
  have ho1 : km + 1 < 0 → km < 0 := by omega
  have ho2 : kn + 1 < 0 → kn < 0 := by omega
  have ho3 : kn + 2 < 0 → kn < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body →
      (km < 0 → Real.cos (env "c" + env "d" * w) ≠ 0) ∧
          (kn < 0 → env "a" * Real.cos (env "c" + env "d" * w) + env "b" *
          Real.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkkm, hkkn] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkkm, hkkn, emp2, emp1, enp1, enp2] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk2]
  · simp only [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((Real.cos (env "c" + env "d" * t)) ^ (km + 2) *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ kn) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkkn, emp2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((Real.cos (env "c" + env "d" * t)) ^ (km + 1) *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, emp1, enp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ3' : HasDerivAt (Φ "I3") ((Real.cos (env "c" + env "d" * t)) ^ km *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn + 2)) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.real, hkkm, enp2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.result) = fun w => (env "a" ^ 2 + env "b" ^ 2) * (env "b" ^ 2)⁻¹ *
            Φ "I1" w + -(2 * env "a" * (env "b" ^ 2)⁻¹) * Φ "I2" w + (env "b" ^ 2)⁻¹ * Φ "I3" w :=
            by
      funext w
      simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body =
        (Real.cos (env "c" + env "d" * t)) ^ km *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ kn := by
      simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkkm, hkkn]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    obtain ⟨hS0, hT0⟩ := hD t hF.self_of_nhds
    have eX0 : (Real.cos (env "c" + env "d" * t)) ^ (km + 2) =
        (Real.cos (env "c" + env "d" * t)) ^ (km) * (Real.cos (env "c" + env "d" * t)) ^ 2 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Real.cos (env "c" + env "d" *
          t)) (km) 2 ((by by_cases hk : km < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show km + ((2 : ℕ) : ℤ) = km + 2 by push_cast; ring] at this
    have eX1 : (Real.cos (env "c" + env "d" * t)) ^ (km + 1) =
        (Real.cos (env "c" + env "d" * t)) ^ (km) * (Real.cos (env "c" + env "d" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Real.cos (env "c" + env "d" *
          t)) (km) 1 ((by by_cases hk : km < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this
    have eX2 : (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn + 1) =
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn) *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
          Real.sin (env "c" + env "d" *
          t)) (kn) 1 ((by by_cases hk : kn < 0; exacts [Or.inl (hT0 hk), Or.inr (by omega)]))
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this
    have eX3 : (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn + 2) =
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ (kn) *
        (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ 2 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
          Real.sin (env "c" + env "d" *
          t)) (kn) 2 ((by by_cases hk : kn < 0; exacts [Or.inl (hT0 hk), Or.inr (by omega)]))
      rwa [show kn + ((2 : ℕ) : ℤ) = kn + 2 by push_cast; ring] at this
    rw [eX0, eX1, eX2, eX3]
    rw [pow_one, pow_one]
    have hP := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    generalize (Real.cos (env "c" + env "d" * t)) ^ km = G0
    generalize (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
        Real.sin (env "c" + env "d" * t)) ^ kn = G1
    generalize Real.sin (env "c" + env "d" * t) = S at hP ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hP ⊢
    field_simp
    linear_combination (G0 * G1 * env "b" ^ 2) * hP

theorem rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.conditions rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body
    rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.result rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hk2 : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkkm : intValue? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm] at h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkn] at h
  have emp2 : intValue? (env "m" + 2) = some (km + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm]; push_cast; ring)
  have emp1 : intValue? (env "m" + 1) = some (km + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkm]; push_cast; ring)
  have enp1 : intValue? (env "n" + 1) = some (kn + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkn]; push_cast; ring)
  have enp2 : intValue? (env "n" + 2) = some (kn + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkn]; push_cast; ring)
  have ho0 : km + 2 < 0 → km < 0 := by omega
  have ho1 : km + 1 < 0 → km < 0 := by omega
  have ho2 : kn + 1 < 0 → kn < 0 := by omega
  have ho3 : kn + 2 < 0 → kn < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body →
      (km < 0 → Complex.cos (env "c" + env "d" * w) ≠ 0) ∧
          (kn < 0 → env "a" * Complex.cos (env "c" + env "d" * w) + env "b" *
          Complex.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkkm, hkkn] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkkm, hkkn, emp2, emp1, enp1, enp2] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hk2]
  · simp only [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((Complex.cos (env "c" + env "d" * t)) ^ (km + 2) *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ kn) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkkn, emp2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((Complex.cos (env "c" + env "d" * t)) ^ (km + 1) *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, emp1, enp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ3' : HasDerivAt (Φ "I3") ((Complex.cos (env "c" + env "d" * t)) ^ km *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn + 2)) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.complex, hkkm, enp2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.result) = fun w => (env "a" ^ 2 + env "b" ^ 2) * (env "b" ^ 2)⁻¹ *
            Φ "I1" w + -(2 * env "a" * (env "b" ^ 2)⁻¹) * Φ "I2" w + (env "b" ^ 2)⁻¹ * Φ "I3" w :=
            by
      funext w
      simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body =
        (Complex.cos (env "c" + env "d" * t)) ^ km *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ kn := by
      simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, eval, FieldInterpretation.complex, hkkm, hkkn]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    obtain ⟨hS0, hT0⟩ := hD t hF.self_of_nhds
    have eX0 : (Complex.cos (env "c" + env "d" * t)) ^ (km + 2) =
        (Complex.cos (env "c" + env "d" * t)) ^ (km) * (Complex.cos (env "c" + env "d" * t)) ^ 2 :=
        by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Complex.cos (env "c" + env "d" *
          t)) (km) 2 ((by by_cases hk : km < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show km + ((2 : ℕ) : ℤ) = km + 2 by push_cast; ring] at this
    have eX1 : (Complex.cos (env "c" + env "d" * t)) ^ (km + 1) =
        (Complex.cos (env "c" + env "d" * t)) ^ (km) * (Complex.cos (env "c" + env "d" * t)) ^ 1 :=
        by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (Complex.cos (env "c" + env "d" *
          t)) (km) 1 ((by by_cases hk : km < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this
    have eX2 : (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn + 1) =
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn) *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
          Complex.sin (env "c" + env "d" *
          t)) (kn) 1 ((by by_cases hk : kn < 0; exacts [Or.inl (hT0 hk), Or.inr (by omega)]))
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this
    have eX3 : (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn + 2) =
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ (kn) *
        (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ 2 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
          Complex.sin (env "c" + env "d" *
          t)) (kn) 2 ((by by_cases hk : kn < 0; exacts [Or.inl (hT0 hk), Or.inr (by omega)]))
      rwa [show kn + ((2 : ℕ) : ℤ) = kn + 2 by push_cast; ring] at this
    rw [eX0, eX1, eX2, eX3]
    rw [pow_one, pow_one]
    have hP := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    generalize (Complex.cos (env "c" + env "d" * t)) ^ km = G0
    generalize (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
        Complex.sin (env "c" + env "d" * t)) ^ kn = G1
    generalize Complex.sin (env "c" + env "d" * t) = S at hP ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hP ⊢
    field_simp
    linear_combination (G0 * G1 * env "b" ^ 2) * hP

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.5 #38: splitting into three integrals. -/
theorem rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.conditions
      rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.body rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.result
      rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, hl2, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.2 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 2) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).fun_add
    (h3.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (I.cos (c + d * t)) (m + 2) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  have hp4 : P.pow (I.cos (c + d * t)) (m + 1) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 h3 hp1 hp2 hp3 hp4
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  generalize P.pow (I.cos (c + d * t)) (m + 2) = W4 at *
  generalize P.pow (I.cos (c + d * t)) (m + 1) = W5 at *
  generalize P.pow (I.cos (c + d * t)) m = W6 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_real : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_off_all_cuts : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_complex : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy_holds_complex_integer_exponents : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy, rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy_holds_complex : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy, rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy_holds_real : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy, rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy_holds_real_integer_exponents : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy, rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate_holds_real_integer_exponents
