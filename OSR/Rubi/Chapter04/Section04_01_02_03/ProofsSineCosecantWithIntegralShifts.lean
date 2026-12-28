module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules001To036
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals

@[expose] public noncomputable section

/-! # Redistribute integral shifts between sine and cosecant -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Only the orders shifted across reciprocal bases must be integral on this chart. -/
def rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts : CalculusRule :=
  { rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:27"
    conditions := [.int (.var "m"), .int (.var "n")] }

theorem rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts.conditions
      rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts.body rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts.result
      rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts,
    rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨M0, hi_m⟩, ⟨N0, hi_n⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have z2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.sin (e + f * x) ≠ 0 := by
    intro x s0
    exact s0
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 →
      b + a * I.sin (e + f * x) = (a + b * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 →
      d + c * I.sin (e + f * x) = (c + d * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑N0 : 𝕜) = ((M0 + N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_g : g ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h1.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h1, h3, h5] with x s0 h1x h3x h5x
      first
        | (exact K.defined_of_eq_add_int ((-M0) + (-N0)) h1x (by push_cast; ring))
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h3x) (z2 x s0)))
        | (rw [e2 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h5x) (z2 x s0)))
  refine ⟨K.int_defined _ _ n_g, ?_⟩
  have s0 := hs.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0]
  rw [e2 t s0]
  rw [K.pow_eq_pow_mul_zpow ((-M0) + (-N0)) h1t (show p + (-(↑M0 : 𝕜)) + (-(↑N0 : 𝕜)) = p +
    (((-M0) + (-N0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (g * I.sin (e + f * t)) p = W at *
  generalize a + b * I.fn .csc (e + f * t) = B1 at *
  generalize c + d * I.fn .csc (e + f * t) = B2 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ n_g]
  field_simp

theorem rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts_holds_real : rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts.HoldsForAllExponents .real :=
  rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts_holds_complex : rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Only the orders shifted across reciprocal bases must be integral on this chart. -/
def rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts : CalculusRule :=
  { rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting with
    id := "integration.rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:33"
    conditions := [.int (.var "m"), .int (.var "n")] }

theorem rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts.conditions
      rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts.body rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts.result
      rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts,
    rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨M0, hi_m⟩, ⟨N0, hi_n⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 →
      b + a * I.fn .csc (e + f * x) = (a + b * I.sin (e + f * x)) * I.fn .csc (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 →
      d + c * I.fn .csc (e + f * x) = (c + d * I.sin (e + f * x)) * I.fn .csc (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑N0 : 𝕜) = ((M0 + N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_g : g ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h2.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h2, h3, h4] with x s0 h2x h3x h4x
      first
        | exact fc.csc_of _ s0
        | (exact K.defined_of_eq_add_int ((-M0) + (-N0)) h2x (by push_cast; ring))
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h3x) (z1 x s0)))
        | (rw [e2 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h4x) (z1 x s0)))
  refine ⟨K.int_defined _ _ n_g, ?_⟩
  have s0 := hs.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0]
  rw [e2 t s0]
  rw [K.pow_eq_pow_mul_zpow ((-M0) + (-N0)) h2t (show p + (-(↑M0 : 𝕜)) + (-(↑N0 : 𝕜)) = p +
    (((-M0) + (-N0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (g * I.fn .csc (e + f * t)) p = W at *
  generalize a + b * I.sin (e + f * t) = B1 at *
  generalize c + d * I.sin (e + f * t) = B2 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ n_g]
  field_simp

theorem rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts_holds_real : rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts.HoldsForAllExponents .real :=
  rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts_holds_complex : rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- A constant-angle sample where the determinant vanishes and every exponent is integral. -/
noncomputable def integralSineShiftSample {𝕜 : Type} [RCLike 𝕜] (s : String) : 𝕜 :=
  if s = "e" then (Real.pi / 2 : ℝ) else if s = "f" || s = "b" || s = "d" then 0 else 1

theorem rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts_instance_real :
    let r := rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts
    let e := (integralSineShiftSample : String → ℝ)
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real e c) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
        (Function.update e "x" v) r.body := by
  have h : ∃ z : ℤ, (1 : ℝ) = z := ⟨1, by simp⟩
  simp [integralSineShiftSample, rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts, rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, RealFunctions.csc,
    PowerExtension.real, Real.sin_pi_div_two, intValue_real_one, h]

theorem rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts_instance_complex :
    let r := rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts
    let e := (integralSineShiftSample : String → ℂ)
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex e c) ∧
      ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
        (Function.update e "x" v) r.body := by
  have h : ∃ z : ℤ, (1 : ℂ) = z := ⟨1, by simp⟩
  simp [integralSineShiftSample, rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewritingWithIntegralShifts, rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.csc,
    PowerExtension.complex, Real.sin_pi_div_two, ← Complex.ofReal_sin, intValue_complex_one, h]

theorem rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts_instance_real :
    let r := rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts
    let e := (integralSineShiftSample : String → ℝ)
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real e c) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
        (Function.update e "x" v) r.body := by
  have h : ∃ z : ℤ, (1 : ℝ) = z := ⟨1, by simp⟩
  simp [integralSineShiftSample, rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts, rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, RealFunctions.csc,
    PowerExtension.real, Real.sin_pi_div_two, intValue_real_one, h]

theorem rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts_instance_complex :
    let r := rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts
    let e := (integralSineShiftSample : String → ℂ)
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex e c) ∧
      ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
        (Function.update e "x" v) r.body := by
  have h : ∃ z : ℤ, (1 : ℂ) = z := ⟨1, by simp⟩
  simp [integralSineShiftSample, rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewritingWithIntegralShifts, rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.csc,
    PowerExtension.complex, Real.sin_pi_div_two, ← Complex.ofReal_sin, intValue_complex_one, h]

end OSR.Rubi
