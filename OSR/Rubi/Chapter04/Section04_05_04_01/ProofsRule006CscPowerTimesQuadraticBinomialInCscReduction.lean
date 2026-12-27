module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedRules001To027
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

/-- 4.5.4.1 #6: rewriting as another integral. -/
theorem rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.conditions
      rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.body
      rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.result rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v))
    hb2.self_of_nhds ((hcs').const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : b * cn = z2 at *
  generalize hw1 : C * m + A * (m + 1) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn2 hn3 hb20
  grind

theorem rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.conditions rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.body
    rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.result rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.integrals
  intro env hc t hF
  have hn2_0 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction])
  have hn2_1 : env "m" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹) ≠ 0) := by
    intro w h
    simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, RealFunctions.csc] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one,
        RealFunctions.csc] at h hn2_0 hn2_1 ⊢
    tauto
  · simp only [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "b" *
        (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.result) =
            fun w => (((((-1) * env "C") *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ^ (m)) *
            ((env "f" * (env "m" + 1)))⁻¹) +
            (((env "C" * env "m") + (env "A" * (env "m" + 1))) * ((env "m" + 1))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, RealFunctions.csc,
          Real.cot_eq_cos_div_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction.body =
        ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m) *
        (env "A" + (env "C" * ((Real.sin ((env "e" + (env "f" * t))))⁻¹) ^ 2)) := by
      simp [rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hB0⟩ := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (((-1) *
        env "C"))).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0)))).mul (hasDerivAt_const t (((env "f" * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply]
    have hn2_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "C") * hP
    · have hdm : (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ m =
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m + 1) =
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m + 2) =
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) *
          ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize ((env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "C"*env "b"*env "f"*P*((m : ℤ) : ℝ) + env "C"*env "b"*env "f"*P) * hP

end

end OSR.Rubi
