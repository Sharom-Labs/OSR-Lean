module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules051To066WithPowersOfCscAndLinearInCsc
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To016WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules017To030WithPowersOfLinearInCscAndCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules031To050WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:52"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))),
    ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13763
  description := "RUBI 4.5.1.2 #52"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:52" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#52"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.conditions rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.body rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.result rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> tauto
  · simp only [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul ((-1 : ℝ))).add (hΦ2.const_mul (1)))
    convert hD using 1
    · funext v
      simp [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals ring1
    · simp [rubi04_05_01_02Rule052CscSquaredOverSqrtOfLinearInCscExpansion, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.conditions rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.body
    rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.result rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) := by
    intro w h
    simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
    tauto
  have hs0 := (hD t hF.self_of_nhds).1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, RealFunctions.csc, (hD w hw).1]
      exact (hD w hw).2
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, em1, RealFunctions.csc, (hD w hw).1]
      exact fun h => (hD w hw).2 (by omega)
  · filter_upwards with w
    simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((Real.sin (env "e" + env "f" * t))⁻¹ *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((Real.sin (env "e" + env "f" * t))⁻¹ *
            (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, em1, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.result) =
        fun w => -(env "a" * (env "b")⁻¹) * Φ "I1" w + (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.body =
        ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2 *
            (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m := by
      simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have e1 : (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
            (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m = Q
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 ⊢
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.1.2 #52: splitting into two integrals. -/
theorem rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.conditions
      rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.body
      rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.result rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).neg).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hb20
  grind

theorem rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_real : rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_complex : rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion_holds_complex : rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion, rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion_holds_real : rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion, rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion, rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate]) (by simp)
    rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansionNondegenerate_holds_real_integer_exponents
