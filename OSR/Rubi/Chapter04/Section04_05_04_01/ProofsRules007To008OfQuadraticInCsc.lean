module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedRules001To027
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["b", "e", "f", "A", "B", "C", "m"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 13365
  description := "RUBI 4.5.4.1 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):7" "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#7"

/-- integration.rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "a")) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "B")) (.var "a")) (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int 2) (.var "A")) (.var "C")))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.var "a") (.var "C")) (.app2 .mul (.var "B") (.var "b")))) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))]
  independent := ["a", "b", "e", "f", "A", "B", "C"]
  conditions := [.ne (.app2 .mul (.int 2) (.var "f")) (.int 0)]
  priority := 13521
  description := "RUBI 4.5.4.1 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):8" "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#8"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.conditions rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.body
    rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.result rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) := by
    intro w h
    simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
    simp only [ne_eq, mul_eq_zero, not_or, inv_eq_zero]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      have hs := (hD w hw).1
      simp only [ne_eq, mul_eq_zero, not_or, inv_eq_zero] at h
      simp [Defined, eval, FieldInterpretation.real, em1, RealFunctions.csc, hs]
      exact fun h' => (h (by omega)).1
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      have hs := (hD w hw).1
      simp only [ne_eq, mul_eq_zero, not_or, inv_eq_zero] at h
      simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc, hs]
      exact fun h' => (h h').1
  · filter_upwards with w
    simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m +
        1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, em1, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "A" + env "C" * ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.result) =
        fun w => env "B" * (env "b")⁻¹ * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.body =
        (env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
            (env "A" + env "B" * (Real.sin (env "e" + env "f" * t))⁻¹ + env "C" *
            ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2) := by
      simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add hΦ2').congr_deriv ?_
    have e1 : (env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) =
        (env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hs0 := (hD t hF.self_of_nhds).1
    rw [e1]
    generalize (env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m = Q
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 ⊢
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.conditions rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.body
    rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.result rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.integrals
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "f")) (.int 0)) (by simp [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate.result) = fun w => -(env "b") * env "C" *
            (Real.sin (env "e" + env "f" * w))⁻¹ *
            (Real.cos (env "e" + env "f" * w) / Real.sin (env "e" + env "f" * w)) *
            (2 * env "f")⁻¹ + 2⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc, Real.cot_eq_cos_div_sin,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hS := (Real.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hC := (Real.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hSi := hS.inv h0
    have hCot := hC.div hS h0
    refine ((((hSi.const_mul _).mul hCot).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two, RealFunctions.csc, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize Real.sin (env "e" + env "f" * t) = S at hP h0 ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (2*env "C"*env "b") * hP

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion
  _root_.OSR.Rubi.rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm
  _root_.OSR.Rubi.rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.4.1 #7: splitting into two integrals. -/
theorem rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.conditions
      rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.body
      rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.result rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn1 := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add h2).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : b * cn = z2 at *
  field_simp
  subst hz2
  clear hn1 hb20
  grind

theorem rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_real : rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_off_all_cuts : rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_complex : rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion_holds_complex : rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion, rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate]) (by simp)
    rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion_holds_real : rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion, rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate]) (by simp)
    rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion_holds_real_integer_exponents : rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion, rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate]) (by simp)
    rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "f")) (.int 0))]
    (by simp [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule008LinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents
