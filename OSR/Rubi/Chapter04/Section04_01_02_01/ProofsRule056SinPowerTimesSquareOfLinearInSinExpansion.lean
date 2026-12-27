module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 13019
  description := "RUBI 4.1.2.1 #56"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:56" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#56"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.conditions rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.body
    rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.result rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.body →
      True ∧ (m < 0 → env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
    simp only [ne_eq, mul_eq_zero, not_or, true_and]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, FieldInterpretation.real, em1]
      exact fun h' => h (by omega)
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
      exact h
  · filter_upwards with w
    simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, em1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "c" ^ 2 + env "d" ^ 2 * Real.sin (env "e" + env "f" * t) ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.result) =
        fun w => 2 * env "c" * env "d" * (env "b")⁻¹ * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.body =
        (env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
            (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ 2 := by
      simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add hΦ2').congr_deriv ?_
    have e1 : (env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "b" * Real.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "b" * Real.sin (env "e" + env "f" * t)) ^ m = Q
    field_simp
    ring

theorem rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_complex_integer_exponents : rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.conditions rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.body
    rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.result rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.body →
      True ∧ (m < 0 → env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
    simp only [ne_eq, mul_eq_zero, not_or, true_and]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, FieldInterpretation.complex, em1]
      exact fun h' => h (by omega)
    · filter_upwards [hF] with w hw
      have h := (hD w hw).2
      simp only [ne_eq, mul_eq_zero, not_or] at h
      simp [Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
      exact h
  · filter_upwards with w
    simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hb]
  · simp only [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m +
        1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, em1]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "c" ^ 2 + env "d" ^ 2 * Complex.sin (env "e" + env "f" * t) ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.result) =
        fun w => 2 * env "c" * env "d" * (env "b")⁻¹ * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.body =
        (env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
            (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ 2 := by
      simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add hΦ2').congr_deriv ?_
    have e1 : (env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "b" * Complex.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = Q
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
/-- 4.1.2.1 #56: splitting into two integrals. -/
theorem rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.conditions
      rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.body
      rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.result rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add h2).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hb10
  grind

theorem rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_real : rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_off_all_cuts : rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion_holds_complex_integer_exponents : rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion, rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion_holds_complex : rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion, rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion_holds_real : rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion, rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion, rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_real_integer_exponents
