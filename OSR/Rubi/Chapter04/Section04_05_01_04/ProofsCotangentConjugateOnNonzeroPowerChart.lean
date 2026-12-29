module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRules001To024
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Exchanging the conjugate cosecant factor on the nonzero power chart

The product of the two affine cosecant factors is the square of the scaled
cotangent. On the nonzero power chart the product, and hence both factors,
is nonzero. A negative order is not needed to use the integer power law.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The written exchange for any integral order of the affine factor. -/
def rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart : CalculusRule :=
  { rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting with
    id := "integration.rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m:10"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .int (.var "n")] }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart.conditions
      rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart.body
      rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart.result rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart, rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hz, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn .cot (c + d * x)) m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .csc (c + d * x)) k := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x) := by tauto
  have e1 (x : 𝕜) (h : I.fnDefined .csc (c + d * x)) : (a + b * I.fn .csc (c + d * x)) *
      (-a + b * I.fn .csc (c + d * x)) = (a * I.fn .cot (c + d * x)) ^ 2 := by
    linear_combination b ^ 2 * cscr _ h - (1 + I.fn .cot (c + d * x) ^ 2) * hz
  have h20 := K.ne_zero _ _ hb2.self_of_nhds
  have h10 := K.ne_zero _ _ hb1.self_of_nhds
  have he0 := left_ne_zero_of_mul h10
  have hC0 := right_ne_zero_of_mul h10
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hb0 : b = 0 := by simpa using hz
    exact h20 (by simp [hb0])
  have hb4 : ∀ᶠ x in 𝓝 t, -a + b * I.fn .csc (c + d * x) ≠ 0 :=
    (hb1.and hb3).mono fun x h => right_ne_zero_of_mul (a := a + b * I.fn .csc (c + d * x)) (by
      rw [e1 x h.2]
      exact pow_ne_zero 2 (mul_ne_zero ha0 (right_ne_zero_of_mul (K.ne_zero _ _ h.1))))
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have e3 : -((2 : 𝕜) * k) = ((-(2 * k) : ℤ) : 𝕜) := by push_cast; ring
  rw [e3, e2]
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn .cot (c + d * x)) (m + (2 * k : ℤ)) :=
    hb1.mono fun x h => K.defined_add_int _ h
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined (-a + b * I.fn .csc (c + d * x)) k :=
    hb4.mono fun x h => K.int_defined _ _ h
  have hb7 : ∀ᶠ x in 𝓝 t, ¬P.pow (-a + b * I.fn .csc (c + d * x)) k = 0 ∨
      P.powDefined (P.pow (-a + b * I.fn .csc (c + d * x)) k) (-1) :=
    hb4.mono fun x h => Or.inl (by rw [K.pow_int]; exact zpow_ne_zero k h)
  refine ⟨by tauto, fun Φ h1 => ⟨⟨K.int_defined _ _ ha0, K.int_defined _ _ he0⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have h40 := hb4.self_of_nhds
  rw [K.pow_add_int _ _ _ h10, eq_div_of_mul_eq h40 (e1 t hb3.self_of_nhds)]
  simp only [K.pow_int, mul_zpow, div_zpow, zpow_neg, zpow_mul]
  norm_cast
  have h3 := zpow_ne_zero k h40
  have h4 := zpow_ne_zero k (pow_ne_zero 2 he0)
  field_simp
  simp only [mul_zpow]
  ring

theorem rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart_holds_real : rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_csc_sq_eq_one_add_cot_sq

theorem rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart_holds_complex : rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_csc_sq_eq_one_add_cot_sq

set_option linter.unusedSimpArgs false in
/-- A moving phase and positive cotangent order lie on the written chart. -/
theorem rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart_instance_real :
    let env : String → ℝ := fun s => if s = "c" then (Real.pi : ℝ) / 6 else
      if s = "x" then 0 else if s = "m" then 2 else if s = "n" then -1 else 1
    let r := rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart, rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Real.cot_eq_cos_div_sin, RealFunctions.csc, Real.sin_pi_div_six, Real.cos_pi_div_six]

set_option linter.unusedSimpArgs false in
/-- A moving phase and positive cotangent order lie on the written chart. -/
theorem rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart_instance_complex :
    let env : String → ℂ := fun s => if s = "c" then (Real.pi : ℂ) / 6 else
      if s = "x" then 0 else if s = "m" then 2 else if s = "n" then -1 else 1
    let r := rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingOnNonzeroPowerChart, rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cot_eq_cos_div_sin, ComplexFunctions.csc, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have hc : (↑Real.pi : ℂ) / 6 = ((Real.pi / 6 : ℝ) : ℂ) := by push_cast; norm_num
  have hs : Complex.sin ((↑Real.pi : ℂ) / 6) = 1 / 2 := by
    rw [hc, ← Complex.ofReal_sin, Real.sin_pi_div_six]; norm_num
  have hcos : Complex.cos ((↑Real.pi : ℂ) / 6) ≠ 0 := by
    rw [hc, ← Complex.ofReal_cos, Real.cos_pi_div_six, Complex.ofReal_ne_zero]
    positivity
  rw [hs]
  refine ⟨⟨by norm_num, .inr ⟨⟨hcos, by norm_num⟩, ⟨2, by norm_num⟩⟩⟩,
    by norm_num, .inr ⟨by norm_num, ⟨-1, by norm_num⟩⟩⟩

end OSR.Rubi
