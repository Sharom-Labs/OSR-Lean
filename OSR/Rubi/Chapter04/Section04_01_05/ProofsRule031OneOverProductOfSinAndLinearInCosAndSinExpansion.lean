module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi04_01_02_01Rule031TwoPowersOfLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_1_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m:31"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int (1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .ne (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .gt (.var "n") (.int (0)), .gt (.int (1)) (.var "n"), .or (.int (.app2 .mul (.int (2)) (.var "m"))) (.int (.var "m")), .or (.int (.app2 .mul (.int (2)) (.var "m"))) (.eq (.var "c") (.int (0))), .or (.int (.app2 .mul (.int (2)) (.var "n"))) (.int (.var "m")), .or (.int (.app2 .mul (.int (2)) (.var "n"))) (.eq (.var "c") (.int (0)))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 3327
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#31", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi04_01_02_02Rule031CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionCopy : CalculusRule where
  id := "integration.release4173_4_1_2_2_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:31"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "p"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int (1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.var "f")) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "g") (.int (2))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int (1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "p"))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)), .gt (.int (-1)) (.var "m"), .gt (.var "p") (.int (1)), .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int (1))) (.int (0)), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  priority := 3426
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#31", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy_holds_real_integer_exponents : rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.conditions rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.body
    rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.result rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" * Real.cos (env "c" + env "d" * w) + env "b" *
          Real.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real] at h ⊢
      tauto
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hl]
  · simp only [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (Real.cot (env "c" + env "d" * t)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((env "b" * Real.cos (env "c" + env "d" * t) - env "a" *
            Real.sin (env "c" + env "d" * t)) *
            (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
            Real.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      try ring
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.integrals.map (·.1)) Φ
        "x" w) rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.result) =
        fun w => (env "a")⁻¹ * Φ "I1" w + -(env "a")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.body =
        (Real.sin (env "c" + env "d" * t) *
            (env "a" * Real.cos (env "c" + env "d" * t) + env "b" *
            Real.sin (env "c" + env "d" * t)))⁻¹ := by
      simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hB0, hD0⟩ := hD t hF.self_of_nhds
    have hsc := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rw [Real.cot_eq_cos_div_sin]
    generalize Real.sin (env "c" + env "d" * t) = S at hsc hB0 hD0 ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hsc hB0 hD0 ⊢
    generalize hE : env "a" * C + env "b" * S = D at hD0 ⊢
    have key : C * D - S * (env "b" * C - env "a" * S) = env "a" :=
        by rw [← hE]; linear_combination env "a" * hsc
    rw [show (env "a")⁻¹ * (C / S) + -(env "a")⁻¹ * ((env "b" * C - env "a" * S) * D⁻¹) =
        (C * D - S * (env "b" * C - env "a" * S)) / (env "a" * S * D) by field_simp; try ring, key]
    field_simp

theorem rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy_holds_complex_integer_exponents : rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.conditions rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.body
    rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.result rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.integrals
  intro env hc t hF
  have hl : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.body →
      Complex.sin (env "c" + env "d" * w) ≠ 0 ∧ env "a" * Complex.cos (env "c" + env "d" * w) +
          env "b" * Complex.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex] at h ⊢
      tauto
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hl]
  · simp only [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (Complex.cot (env "c" + env "d" * t)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((env "b" * Complex.cos (env "c" + env "d" * t) - env "a" *
            Complex.sin (env "c" + env "d" * t)) *
            (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
            Complex.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      try ring
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.integrals.map (·.1)) Φ
        "x" w) rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.result) =
        fun w => (env "a")⁻¹ * Φ "I1" w + -(env "a")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.body =
        (Complex.sin (env "c" + env "d" * t) *
            (env "a" * Complex.cos (env "c" + env "d" * t) + env "b" *
            Complex.sin (env "c" + env "d" * t)))⁻¹ := by
      simp [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hB0, hD0⟩ := hD t hF.self_of_nhds
    have hsc := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rw [Complex.cot_eq_cos_div_sin]
    generalize Complex.sin (env "c" + env "d" * t) = S at hsc hB0 hD0 ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hsc hB0 hD0 ⊢
    generalize hE : env "a" * C + env "b" * S = D at hD0 ⊢
    have key : C * D - S * (env "b" * C - env "a" * S) = env "a" :=
        by rw [← hE]; linear_combination env "a" * hsc
    rw [show (env "a")⁻¹ * (C / S) + -(env "a")⁻¹ * ((env "b" * C - env "a" * S) * D⁻¹) =
        (C * D - S * (env "b" * C - env "a" * S)) / (env "a" * S * D) by field_simp; try ring, key]
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.conditions rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.body rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.result rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  have H3 := hc
  have hn1 : I.sin (c + d * x) ≠ 0 := fun h => hF (by linear_combination (a * I.cos (c + d * x) + b * I.sin (c + d * x)) * h)
  have hn3 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := fun h => hF (by linear_combination I.sin (c + d * x) * h)
  have hn4 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨(L.fn.cot_of _ hn1), hn4⟩, ⟨H3, H3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((1) / a) (L.fn.cot_eq (c + d * x)) ?_
  refine eq_of_eq_add_mul_sub ((1) / (I.sin (c + d * x) * (a * I.cos (c + d * x) + b * I.sin (c + d * x)))) (L.fn.cos_sq_eq (c + d * x)) ?_
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize I.fn .cot (c + d * x) = X3 at *
  generalize eD1 : a * X2 + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy_holds_real : rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.HoldsForAllExponents .real := rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy_holds_complex : rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_05Rule031OneOverProductOfSinAndLinearInCosAndSinExpansionListCopy_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
