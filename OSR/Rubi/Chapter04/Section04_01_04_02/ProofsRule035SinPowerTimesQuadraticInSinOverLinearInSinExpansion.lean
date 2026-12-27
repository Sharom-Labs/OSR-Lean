module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules030To042WithPowersOfQuadraticInCosOrSin
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules001To014WithPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules015To029WithPowersOfLinearInSin
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "C") (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))),
    ("I2", (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))),
    ("I3", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "C", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0),
    .ne (.app2 .mul (.var "b") (.var "d")) (.int 0)]
  priority := 12733
  description := "RUBI 4.1.4.2 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):35" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#35"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.conditions rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.body
    rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.result rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hbd : env "b" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkk] at h
  have hb : env "b" ≠ 0 := left_ne_zero_of_mul hbd
  have hd : env "d" ≠ 0 := right_ne_zero_of_mul hbd
  have enp1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ho0 : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.body →
      (k < 0 → env "d" * Real.sin (env "e" + env "f" * w) ≠ 0) ∧ env "a" + env "b" *
          Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkk, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkk, enp1, Toolkit.intValue_real_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hd]
  · simp only [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" * Real.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkk, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, enp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ3' : HasDerivAt (Φ "I3") ((env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.real, hkk, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.result) = fun w => (env "b" * env "B" - env "a" * env "C") *
            (env "b" ^ 2)⁻¹ * Φ "I1" w + env "C" * (env "b" * env "d")⁻¹ * Φ "I2" w +
            (env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C") *
            (env "b" ^ 2)⁻¹ * Φ "I3" w := by
      funext w
      simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.body =
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
        (env "A" + env "B" * Real.sin (env "e" + env "f" * t) + env "C" *
        (Real.sin (env "e" + env "f" * t)) ^ 2) *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t))⁻¹ := by
      simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, eval, FieldInterpretation.real, hkk, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    obtain ⟨hS0, hA0⟩ := hD t hF.self_of_nhds
    have eX0 : (env "d" * Real.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ (k) *
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "d" *
          Real.sin (env "e" + env "f" *
          t)) (k) 1 ((by by_cases hk : k < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show k + ((1 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
    rw [eX0]
    rw [pow_one]
    generalize (env "d" * Real.sin (env "e" + env "f" * t)) ^ k = G0
    generalize hE : env "a" + env "b" * Real.sin (env "e" + env "f" * t) = Dz at hA0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_complex_integer_exponents : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.conditions rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.body
    rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.result rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hbd : env "b" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkk] at h
  have hb : env "b" ≠ 0 := left_ne_zero_of_mul hbd
  have hd : env "d" ≠ 0 := right_ne_zero_of_mul hbd
  have enp1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ho0 : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.body →
      (k < 0 → env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0) ∧ env "a" + env "b" *
          Complex.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkk, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkk, enp1, Toolkit.intValue_complex_neg_one] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb, hd]
  · simp only [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" * Complex.sin (env "e" + env "f" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkk, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k +
        1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, enp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ3' : HasDerivAt (Φ "I3") ((env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ3 using 1
      simp [eval, FieldInterpretation.complex, hkk, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.result) = fun w => (env "b" * env "B" - env "a" * env "C") *
            (env "b" ^ 2)⁻¹ * Φ "I1" w + env "C" * (env "b" * env "d")⁻¹ * Φ "I2" w +
            (env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C") *
            (env "b" ^ 2)⁻¹ * Φ "I3" w := by
      funext w
      simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.body =
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
        (env "A" + env "B" * Complex.sin (env "e" + env "f" * t) + env "C" *
        (Complex.sin (env "e" + env "f" * t)) ^ 2) *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t))⁻¹ := by
      simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, eval, FieldInterpretation.complex, hkk, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).add (hΦ3'.const_mul _)).congr_deriv ?_
    obtain ⟨hS0, hA0⟩ := hD t hF.self_of_nhds
    have eX0 : (env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k + 1) =
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ (k) *
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "d" *
          Complex.sin (env "e" + env "f" *
          t)) (k) 1 ((by by_cases hk : k < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show k + ((1 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
    rw [eX0]
    rw [pow_one]
    generalize (env "d" * Complex.sin (env "e" + env "f" * t)) ^ k = G0
    generalize hE : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) = Dz at hA0 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_04_02Rule013TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_04_02Rule004PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule020TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule003PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_04_02Rule001TwoPowersOfLinearInSinTimesQuadraticInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_02Rule014TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule019TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule002TwoPowersOfLinearInSinTimesQuadraticBinomialInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_02Rule036SinPowerTimesQuadraticBinomialInSinOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_04_02Rule017TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule018TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule006PowerOfLinearInSinTimesLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule011TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule012TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule005PowerOfLinearInSinTimesLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule015TwoPowersOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule016TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.4.2 #35: splitting into three integrals. -/
theorem rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.conditions
      rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.body
      rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.result rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : d * sn = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hn3 hn4 hb10 hb20
  grind

theorem rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_real : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_off_all_cuts : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion_holds_complex_integer_exponents : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion, rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion_holds_complex : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion, rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion_holds_real : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion, rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion, rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_04_02Rule035SinPowerTimesQuadraticInSinOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents
