module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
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

/-- integration.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))),
    ("I2", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13017
  description := "RUBI 4.1.2.1 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:23" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#23"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.conditions rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.body
    rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.result rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
    simp only [ne_eq]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq] at h
      simp [Defined, eval, FieldInterpretation.real, hkm]
      exact h
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq] at h
      simp [Defined, eval, FieldInterpretation.real, em1]
      exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Real.sin (env "e" + env "f" * t)) ^ m) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, em1]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.result) =
        fun w => (env "b" * env "c" - env "a" * env "d") * (env "b")⁻¹ * Φ "I1" w +
          env "d" * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
      ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
          (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) := by
      simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have e1 : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
          (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hD t hF.self_of_nhds hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    field_simp
    ring

theorem rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate_holds_complex_integer_exponents : rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.conditions rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.body
    rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.result rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
    simp only [ne_eq]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq] at h
      simp [Defined, eval, FieldInterpretation.complex, hkm]
      exact h
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp only [ne_eq] at h
      simp [Defined, eval, FieldInterpretation.complex, em1]
      exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hb]
  · simp only [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ m) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkm]
    have hΦ2' : HasDerivAt (Φ "I2")
        ((env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, em1]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.result) =
        fun w => (env "b" * env "c" - env "a" * env "d") * (env "b")⁻¹ * Φ "I1" w +
          env "d" * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
      ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
          (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) := by
      simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have e1 : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
          (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hD t hF.self_of_nhds hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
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

set_option maxHeartbeats 1000000 in
omit [CharZero 𝕜] in
/-- 4.1.2.1 #23: splitting into two integrals. -/
theorem rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.conditions
      rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.body
      rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.result rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  clear hn1 hn2 hn3 hb10
  grind

theorem rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate_holds_real : rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate_holds_off_all_cuts : rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion_holds_complex_integer_exponents : rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion, rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion_holds_complex : rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion, rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion_holds_real : rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion, rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion, rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansionNondegenerate_holds_real_integer_exponents
