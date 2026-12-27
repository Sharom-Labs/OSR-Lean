module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.ExponentialForm
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.Tangent
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.var "f")) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 12687
  description := "RUBI 4.3.10 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:17" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#17"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.conditions rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.body
    rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.result rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hab : env "a" ^ 2 + env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0))
      (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hdab := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.pow (.var "a")
    (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate])
  have hd : env "d" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hdab
  have hfab := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2))
    (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate])
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hfab
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧ env "a" + env "b" *
          Real.tan (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · simp only [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.result) = fun w => -(env "c" + env "d" * w) ^ 2 *
            (2 * env "d" * (env "a" ^ 2 + env "b" ^ 2))⁻¹ + -(env "b") * (env "c" + env "d" * w) *
            (env "f" * (env "a" ^ 2 + env "b" ^ 2) *
            (env "a" + env "b" * Real.tan (env "e" + env "f" * w)))⁻¹ +
            (env "f" * (env "a" ^ 2 + env "b" ^ 2))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t h0.1
    have hV := hasDerivAt_const_add_mul_variable (env "c") (env "d") t
    have hA2 := (((hT.const_mul (env "b")).const_add (env "a")).const_mul
      (env "f" * (env "a" ^ 2 + env "b" ^ 2))).inv (mul_ne_zero (mul_ne_zero hf hab) h0.2)
    refine ((((hV.pow 2).neg.mul_const _).add ((hV.const_mul _).mul hA2)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    obtain ⟨-, hD0⟩ := h0
    generalize Real.tan (env "e" + env "f" * t) = T at hD0 ⊢
    generalize hE : env "a" + env "b" * T = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.conditions rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.body
    rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.result rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hab : env "a" ^ 2 + env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0))
      (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hdab := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.pow (.var "a")
    (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate])
  have hd : env "d" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hdab
  have hfab := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2))
    (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate])
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hfab
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧ env "a" + env "b" *
          Complex.tan (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · simp only [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.result) = fun w => -(env "c" + env "d" * w) ^ 2 *
            (2 * env "d" * (env "a" ^ 2 + env "b" ^ 2))⁻¹ + -(env "b") * (env "c" + env "d" * w) *
            (env "f" * (env "a" ^ 2 + env "b" ^ 2) *
            (env "a" + env "b" * Complex.tan (env "e" + env "f" * w)))⁻¹ +
            (env "f" * (env "a" ^ 2 + env "b" ^ 2))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t h0.1
    have hV := hasDerivAt_const_add_mul_variable (env "c") (env "d") t
    have hA2 := (((hT.const_mul (env "b")).const_add (env "a")).const_mul
      (env "f" * (env "a" ^ 2 + env "b" ^ 2))).inv (mul_ne_zero (mul_ne_zero hf hab) h0.2)
    refine ((((hV.pow 2).neg.mul_const _).add ((hV.const_mul _).mul hA2)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    obtain ⟨-, hD0⟩ := h0
    generalize Complex.tan (env "e" + env "f" * t) = T at hD0 ⊢
    generalize hE : env "a" + env "b" * T = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.10 #24: rewriting as the same integral. -/
theorem rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated.conditions
      rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated.body rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated.result
      rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_real : rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_complex : rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion.conditions rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion.body rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion.result rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  have hq1 := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have H2 : a ≠ 0 := by
    rintro rfl
    have hb : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hq1)
    exact hn1 (by rw [hb, zero_mul, add_zero])
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.tan (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (a + b * I.tan (e + f * x)) 2 * (a + b * I.tan (e + f * x))) 1 (L.root_pow _ _ H6 hn1)
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H5, H6⟩, (L.fn.sec_of _ (L.fn.tan_ne _ H5)), ⟨H5, Or.inr hp1.1⟩, mul_ne_zero (H7) (hn1)⟩, mul_ne_zero (by norm_num) (H2), ?_⟩
  have hs1 := L.root_sq _ H6
  refine eq_of_eq_add_mul_sub ((c + d * x) / (2 * a * I.root (a + b * I.tan (e + f * x)) 2)) hs1 ?_
  refine eq_of_eq_add_mul_sub ((I.tan (e + f * x) ^ 2 * (c + d * x)) / (2 * a * I.root (a + b * I.tan (e + f * x)) 2 * (a + b * I.tan (e + f * x)))) hq1 ?_
  refine eq_of_eq_add_mul_sub ((-(a * (c + d * x))) / (2 * I.root (a + b * I.tan (e + f * x)) 2 * (a + b * I.tan (e + f * x)))) (L.fn.tan_sq_sec (L.fn.tan_ne _ H5)) ?_
  generalize I.tan (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.fn .sec (e + f * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion_holds_complex : rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)), (.ne (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction, rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)), (.ne (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction, rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate_holds_real_integer_exponents

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting.conditions rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting.body rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting.result rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  have hab : a ^ 2 + b ^ 2 = 0 := by tauto
  have a0 : a ≠ 0 := by tauto
  have b0 : b ≠ 0 := by tauto
  have hT : I.tanDefined (e + f * x) := by tauto
  have ι0 : (a * b⁻¹) ^ 2 = -1 := by field_simp; linear_combination hab
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I (a * b⁻¹) (e + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H ι0 _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp 2 (2 * a * b⁻¹ * (e + f * x)) (by push_cast; ring)
  have c1 := L.fn.tan_ne _ hT
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => c1 (by rw [c0]; field_simp; linear_combination h)
  have core : a + b * I.tan (e + f * x) = 2 * a * (X0 ^ 2 + 1)⁻¹ := by
    rw [L.fn.tan_eq, s0, c0]
    field_simp
    ring
  have two : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hcore : (2 * a)⁻¹ + I.exp (2 * a * b⁻¹ * (e + f * x)) * (2 * a)⁻¹ = (a + b * I.tan (e + f * x))⁻¹ := by
    rw [x0, core]
    simp only [mul_inv, inv_inv, zpow_ofNat]
    ring_nf <;> rfl
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by tauto
  have hb0 : a + b * I.tan (e + f * x) ≠ 0 := by rw [core]; exact mul_ne_zero (mul_ne_zero two a0) (inv_ne_zero D0)
  rw [hcore, show -(j : 𝕜) = ((-j : ℤ) : 𝕜) by push_cast; ring]
  refine ⟨⟨hF.1, by tauto, L.pow.int_defined _ _ (inv_ne_zero hb0)⟩, ?_⟩
  rw [L.pow.pow_int, L.pow.pow_int, inv_zpow, zpow_neg, inv_inv]

/-- This rewriting uses no extra heads. -/
def rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting.heads : List HeadSemantics := []

/-- Instance: `a = i`, `b = c = d = f = 1`, `e = 0`, `m = 1` and `n = −1`, near `x = 0`. -/
theorem rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting.heads rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting.heads], fun E _ =>
    rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E)⟩

end OSR.Rubi
