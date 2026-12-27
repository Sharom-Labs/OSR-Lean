module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
public import OSR.Toolkit.Sine
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws_integer_exponents (C : DerivativeLaws I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.HoldsIn I := by
  show ReductionHolds I "x" rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.conditions rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.body rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.result rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.integrals
  refine two_integral_expansion_holds_of_pointwise_eq C _ (Toolkit.productOfLinearInSinePowers (Toolkit.exponentMinusOne "m") (.var "n")) (Toolkit.productOfLinearInSinePowers (Toolkit.exponentMinusOne "m") (Toolkit.exponentPlusOne "n"))
    (Toolkit.linearRemainderAfterDivision "c" "d" "a" "b") (Toolkit.quotientOfVariables "d" "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision])
  norm_num [Condition.Holds, Defined, eval] at hd
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision, Toolkit.productOfLinearInSinePowers, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.linearExpression, Defined, eval, hm] at h
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision, Toolkit.productOfLinearInSinePowers, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.linearExpression, Defined, eval, hn] at h
  have em := (I.toInt?_eq _ _).mp hm
  have pos := hcs (.gt (.var "m") (.int 0)) (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision])
  have hpos : 0 < m := Toolkit.int_lt_of_interpretation_lt hlt (by simpa [Condition.Holds, Defined, eval, em] using pos)
  norm_num [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision, Toolkit.productOfLinearInSinePowers, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.linearExpression, Defined, eval, hm, hn] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision, Toolkit.productOfLinearInSinePowers, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.linearExpression, Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.exponentMinusOne, Toolkit.exponentPlusOne, Defined, IsDifferentiable, eval,
    Expr.varList, hm, hn, Toolkit.toInt_sub_one hm, Toolkit.toInt_add_one hn, Toolkit.toInt_neg_one, hd]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero _ n (by grind), ← Toolkit.zpow_pred_mul_self _ m hpos.ne' (by omega)]
  generalize I.sin (env "e" + env "f" * t) = y
  have eq := Toolkit.linear_eq_remainder_add_ratio_mul_linear (env "c") _ (env "a") (env "b") y hd
  linear_combination
    (env "a" + env "b" * y)^(m + -1) * (env "c" + env "d" * y)^n * eq

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_real_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.Holds .real :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_complex_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.Holds .complex :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision_holds_real_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.Holds .real :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision_holds_complex_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.Holds .complex :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open Calculus

def rubi04_01_02_01Rule091TwoPowersOfLinearInSinReduction : CalculusRule := { rubi04_01_02_01Rule091TwoPowersOfLinearInSinReductionCopy with
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "a")) (Toolkit.variableExpression "d"))) (Toolkit.integerExpression 0)), (.ne (Toolkit.sumExpression (Toolkit.powerExpression
    (Toolkit.variableExpression "a") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)), (.ne (Toolkit.sumExpression (Toolkit.powerExpression (Toolkit.variableExpression "c") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1))
    (Toolkit.powerExpression (Toolkit.variableExpression "d") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)), (.gt (Toolkit.variableExpression "m") (Toolkit.integerExpression 0)), (.gt (Toolkit.integerExpression 2) (Toolkit.variableExpression "m")), (.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression (-1))), (.gt (Toolkit.integerExpression 2)
    (Toolkit.variableExpression "n")), (.ne (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.variableExpression "n")) (Toolkit.integerExpression 0)), (.or (Condition.int (Toolkit.variableExpression "m")) (Condition.int (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "m")))), (.or
    (Condition.int (Toolkit.variableExpression "m")) (Condition.int (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "n")))),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:89"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 13020
  description := "RUBI 4.1.2.1 #89"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:89" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#89"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.conditions rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.body
    rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.result rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate])
    have h' : (0 : ℝ) < env "m" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have enp1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ho0 : ¬ m - 1 < 0 := by omega
  have ho1 : ¬ m < 1 := by omega
  have ho2 : ¬ m < 0 := by omega
  have ho3 : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.body →
      (k < 0 → env "c" + env "d" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkk, emm1, enp1] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd]
  · simp only [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m -
        1) * (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, emm1, enp1, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m -
        1) * (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkk, emm1, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.result) = fun w => env "b" * (env "d")⁻¹ * Φ "I1" w +
            -((env "b" * env "c" - env "a" * env "d") * (env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k := by
      simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hC0 := hD t hF.self_of_nhds
    have eX0 : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) (m -
          1) 1 ((Or.inr (by omega)))
      rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
    have eX1 : (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ (k) *
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "c" + env "d" *
          Real.sin (env "e" + env "f" *
          t)) (k) 1 ((by by_cases hk : k < 0; exacts [Or.inl (hC0 hk), Or.inr (by omega)]))
      rwa [show k + ((1 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
    rw [eX0, eX1]
    rw [pow_one, pow_one]
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m - 1) = G0
    generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k = G1
    field_simp
    ring

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.conditions rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.body
    rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.result rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h
  have hmpos : 0 < m := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (0 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have enp1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ho0 : ¬ m - 1 < 0 := by omega
  have ho1 : ¬ m < 1 := by omega
  have ho2 : ¬ m < 0 := by omega
  have ho3 : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.body →
      (k < 0 → env "c" + env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkk, emm1, enp1] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd]
  · simp only [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k + 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, emm1, enp1, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkk, emm1, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.result) = fun w => env "b" * (env "d")⁻¹ * Φ "I1" w +
            -((env "b" * env "c" - env "a" * env "d") * (env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k := by
      simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkk]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain hC0 := hD t hF.self_of_nhds
    have eX0 : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) (m -
          1) 1 ((Or.inr (by omega)))
      rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
    have eX1 : (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "c" + env "d" *
          Complex.sin (env "e" + env "f" *
          t)) (k) 1 ((by by_cases hk : k < 0; exacts [Or.inl (hC0 hk), Or.inr (by omega)]))
      rwa [show k + ((1 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
    rw [eX0, eX1]
    rw [pow_one, pow_one]
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m - 1) = G0
    generalize (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k = G1
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_02_01Rule015SinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule050TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule009TwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule058PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule029TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule060TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.1 #89: splitting into two integrals. -/
theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.conditions
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.body
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.result rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hb10 hb20
  grind

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_real : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_off_all_cuts : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_complex : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.1 #89: splitting into two integrals. -/
theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.conditions
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.body rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.result
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision, Toolkit.productOfLinearInSinePowers, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX,
    Toolkit.exponentPlusOne, Toolkit.exponentMinusOne, Toolkit.linearRemainderCombinationOfIntegrals,
    Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.linearExpression, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (c + d * I.sin (e + f * t)) (n + 1) = P.pow (c + d * I.sin (e + f * t)) n *
    (c + d * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (c + d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  generalize hz2 : c + d * sn1 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_real : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_complex : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.2.1 #92: splitting into two integrals. -/
theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.conditions
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.body rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.result
      rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision, Toolkit.productOfLinearInSinePowers, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX,
    Toolkit.exponentPlusOne, Toolkit.exponentMinusOne, Toolkit.linearRemainderCombinationOfIntegrals,
    Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.linearExpression, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (c + d * I.sin (e + f * t)) (n + 1) = P.pow (c + d * I.sin (e + f * t)) n *
    (c + d * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (c + d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  generalize hz2 : c + d * sn1 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision_holds_real : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision_holds_complex : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy_holds_complex_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy, rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy_holds_complex : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy, rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy_holds_real : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy, rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy_holds_real_integer_exponents : rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy, rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate]) (by simp)
    rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents
