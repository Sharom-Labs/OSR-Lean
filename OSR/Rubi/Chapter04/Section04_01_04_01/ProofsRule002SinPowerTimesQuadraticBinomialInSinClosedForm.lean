module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_04_01.StatedRules001To019
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.1 (a+b sin)^m (A+B sin+C sin^2):2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["b", "e", "f", "A", "C", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.var "m") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 13041
  description := "RUBI 4.1.4.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.1 (a+b sin)^m (A+B sin+C sin^2):2" "4 Trig functions/4.1 Sine/4.1.4.1 (a+b sin)^m (A+B sin+C sin^2).m#2"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section04_01_04_01.zpow_add_one_of_ne_zero_or_nonneg {𝕜 : Type} [Field 𝕜] (A : 𝕜) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) :
    A ^ (k + 1) = A ^ k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_succ]

theorem rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.conditions rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.body
    rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.result
  intro env hc t hF
  have hW : env "b" * env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m")
      (.int 1))) (.int 0)) (by simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "A" * (env "m" + 2) + env "C" * (env "m" + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 2)))
      (.app2 .mul (.var "C") (.app2 .add (.var "m") (.int 1)))) (.int 0))
      (by simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hm : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have e1 : intValue? (env "m" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hb, hf⟩, hm1⟩ := hW'
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.body →
      (k < 0 → env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
    intro hk
    simpa using h hk
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one, hb, hf, hm1]
    intro hk
    exact (mul_ne_zero_iff.mp (h (by omega))).2
  · have ht := hD t hF.self_of_nhds
    set V := env "b" * Real.sin (env "e" + env "f" * t) with hV
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.result) =
        fun w => env "A" * Real.cos (env "e" + env "f" * w) *
          (env "b" * Real.sin (env "e" + env "f" * w)) ^ (k + 1) *
          (env "b" * env "f" * (env "m" + 1))⁻¹ := by
      funext w; simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate, eval, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.body =
        V ^ k * (env "A" + env "C" * Real.sin (env "e" + env "f" * t) ^ 2) := by
      simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, hV]
    rw [hfun, hE]
    have hz : V ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hz0 : V ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hl := hasDerivAt_const_add_mul_variable (env "e") (env "f") t
    have hS := ((Real.hasDerivAt_sin _).comp t hl).const_mul (env "b")
    have hC := ((Real.hasDerivAt_cos _).comp t hl).const_mul (env "A")
    refine ((hC.mul ((hasDerivAt_zpow (k + 1) V hz).comp t hS)).mul_const _).congr_deriv ?_
    simp only [Function.comp_apply, add_sub_cancel_right]
    rw [Section04_01_04_01.zpow_add_one_of_ne_zero_or_nonneg _ _ hz0]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    rw [hk1, hV]
    have hSC := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "b" * Real.sin (env "e" + env "f" * t)) ^ k = P
    generalize Real.sin (env "e" + env "f" * t) = S at hSC ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hSC ⊢
    field_simp
    linear_combination (env "A" * P * env "m" + env "A" * P) * hSC + (-P * S ^ 2) * hrel

theorem rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.conditions rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.body
    rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.result
  intro env hc t hF
  have hW : env "b" * env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m")
      (.int 1))) (.int 0)) (by simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "A" * (env "m" + 2) + env "C" * (env "m" + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.var "m") (.int 2)))
      (.app2 .mul (.var "C") (.app2 .add (.var "m") (.int 1)))) (.int 0))
      (by simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hm : env "m" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hkm
  have e1 : intValue? (env "m" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hb, hf⟩, hm1⟩ := hW'
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.body →
      (k < 0 → env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
    intro hk
    simpa using h hk
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, e1, Toolkit.intValue_complex_neg_one, hb, hf, hm1]
    intro hk
    exact (mul_ne_zero_iff.mp (h (by omega))).2
  · have ht := hD t hF.self_of_nhds
    set V := env "b" * Complex.sin (env "e" + env "f" * t) with hV
    have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.result) =
        fun w => env "A" * Complex.cos (env "e" + env "f" * w) *
          (env "b" * Complex.sin (env "e" + env "f" * w)) ^ (k + 1) *
          (env "b" * env "f" * (env "m" + 1))⁻¹ := by
      funext w; simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate, eval, FieldInterpretation.complex, e1, Toolkit.intValue_complex_neg_one]
    have hE : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.body =
        V ^ k * (env "A" + env "C" * Complex.sin (env "e" + env "f" * t) ^ 2) := by
      simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, hV]
    rw [hfun, hE]
    have hz : V ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hz0 : V ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hl := hasDerivAt_const_add_mul_variable (env "e") (env "f") t
    have hS := ((Complex.hasDerivAt_sin _).comp t hl).const_mul (env "b")
    have hC := ((Complex.hasDerivAt_cos _).comp t hl).const_mul (env "A")
    refine ((hC.mul ((hasDerivAt_zpow (k + 1) V hz).comp t hS)).mul_const _).congr_deriv ?_
    simp only [Function.comp_apply, add_sub_cancel_right]
    rw [Section04_01_04_01.zpow_add_one_of_ne_zero_or_nonneg _ _ hz0]
    have hk1 : ((k + 1 : ℤ) : ℂ) = env "m" + 1 := by rw [hm]; push_cast; ring
    rw [hk1, hV]
    have hSC := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "b" * Complex.sin (env "e" + env "f" * t)) ^ k = P
    generalize Complex.sin (env "e" + env "f" * t) = S at hSC ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hSC ⊢
    field_simp
    linear_combination (env "A" * P * env "m" + env "A" * P) * hSC + (-P * S ^ 2) * hrel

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

/-- 4.1.4.1 #2: closed form. -/
theorem rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.conditions
      rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.body
      rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, ?_⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v))
    hb1p.self_of_nhds (hs.const_mul _))).mul_const _).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hn2 hn3 hb10
  grind

theorem rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate_holds_real : rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate_holds_complex : rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end

end OSR.Rubi
