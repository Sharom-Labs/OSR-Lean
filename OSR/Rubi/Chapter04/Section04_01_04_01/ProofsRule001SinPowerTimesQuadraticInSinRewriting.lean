module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_04_01.StatedRules001To019
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.1 (a+b sin)^m (A+B sin+C sin^2):1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "B") (.app2 .mul (.var "C") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["b", "e", "f", "B", "C", "m"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 12809
  description := "RUBI 4.1.4.1 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.1 (a+b sin)^m (A+B sin+C sin^2):1" "4 Trig functions/4.1 Sine/4.1.4.1 (a+b sin)^m (A+B sin+C sin^2).m#1"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.conditions rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.body
    rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.result rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.body →
      (m < 0 → env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp only [ne_eq, mul_eq_zero, not_or] at h
    simp [Defined, eval, FieldInterpretation.real, em1]
    exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) *
        (env "B" + env "C" * Real.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.body =
        (env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
          (env "B" * Real.sin (env "e" + env "f" * t) +
            env "C" * Real.sin (env "e" + env "f" * t) ^ 2) := by
      simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have e1 : (env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
          (env "b" * Real.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hD t hF.self_of_nhds hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    field_simp

theorem rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.conditions rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.body
    rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.result rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.body →
      (m < 0 → env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp only [ne_eq, mul_eq_zero, not_or] at h
    simp [Defined, eval, FieldInterpretation.complex, em1]
    exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hb]
  · simp only [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) *
        (env "B" + env "C" * Complex.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.result) = fun w => (env "b")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.body =
        (env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
          (env "B" * Complex.sin (env "e" + env "f" * t) +
            env "C" * Complex.sin (env "e" + env "f" * t) ^ 2) := by
      simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have e1 : (env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
          (env "b" * Complex.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hD t hF.self_of_nhds hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1]
    generalize (env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_04_01Rule007PowerOfLinearInSinTimesQuadraticBinomialInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule015PowerOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule014PowerOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.4.1 #1: raising `m` by 1. -/
theorem rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.conditions
      rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.body
      rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.result rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "B" = B, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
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

theorem rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate_holds_real : rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate_holds_off_all_cuts : rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate_holds_complex : rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting_holds_complex_integer_exponents : rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate) rfl []
    (by simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting, rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate]) (by simp)
    rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting_holds_complex : rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate) rfl []
    (by simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting, rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate]) (by simp)
    rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting_holds_real : rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate) rfl []
    (by simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting, rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate]) (by simp)
    rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting_holds_real_integer_exponents : rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate) rfl []
    (by simp [rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting, rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate]) (by simp)
    rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewritingNondegenerate_holds_real_integer_exponents
