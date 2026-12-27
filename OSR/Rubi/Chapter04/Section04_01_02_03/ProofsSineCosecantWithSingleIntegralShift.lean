module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules001To036
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals

@[expose] public noncomputable section

/-! # Redistribute integral shifts between sine and cosecant -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Only the orders shifted across reciprocal bases must be integral on this chart. -/
def rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts : CalculusRule :=
  { rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting with
    id := "integration.rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:30"
    conditions := [.int (.var "m")] }

theorem rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts.conditions
      rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts.body rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts.result
      rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts.integrals := by
  let K := L.pow
  let fc := L.fn
  intro env hcs t hF
  simp [rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts,
    rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨M0, hi_m⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h3] with x h
    exact fc.csc_ne _ h
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 →
      b + a * I.fn .csc (e + f * x) = (a + b * I.sin (e + f * x)) * I.fn .csc (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have key := (hs.and h1).mono fun x ⟨hS, hP⟩ => by
    have hv : (I.fn .csc (e + f * x)) = (I.sin (e + f * x))⁻¹ := by simp [fc.csc_eq]

    have hd := K.defined_of_eq_add_int M0 hP (show (M0 : 𝕜) + p = p + M0 by ring)
    have hk := J.inv _ _ (L.pow_neg_defined hd)
    rw [neg_neg, ← hv, L.pow_neg hd] at hk
    have hval : (P.pow (I.fn .csc (e + f * x)) ((M0 : 𝕜) + p))⁻¹ = P.pow (I.sin (e + f * x)) ((M0 : 𝕜) + p) := by
      simpa only [inv_inv] using congrArg Inv.inv hk.2
    exact And.intro hk.1 (And.intro (L.pow_ne hk.1) hval)
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h2, h4, key] with x hS hA hB hK
      first
        | exact fc.csc_of _ hS
        | exact hB
        | exact hK.1
        | exact Or.inl hK.2.1
        | (rw [e1 x hS]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ hA) (by rw [fc.csc_eq]; exact inv_ne_zero hS)))
  have s0 := hs.self_of_nhds
  have hP := K.ne_zero _ _ h1.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0, K.pow_int]
  rw [key.self_of_nhds.2.2, K.pow_int]
  rw [K.pow_eq_pow_mul_zpow M0 hP (show (M0 : 𝕜) + p = p + M0 by ring)]
  simp only [fc.csc_eq, mul_zpow, inv_zpow]
  field_simp [zpow_ne_zero M0 s0]

theorem rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts_holds_real : rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts.HoldsForAllExponents .real :=
  rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts_holds_of_laws FieldInterpretation.real PowerExtension.real InterpretationLaws.real (PowerIdentities.realWithHeads _)

theorem rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts_holds_complex : rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts_holds_of_laws FieldInterpretation.complex PowerExtension.complex InterpretationLaws.complex (PowerIdentities.complexWithHeads _)

/-- Only the orders shifted across reciprocal bases must be integral on this chart. -/
def rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts : CalculusRule :=
  { rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting with
    id := "integration.rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:36"
    conditions := [.int (.var "n")] }

theorem rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts.conditions
      rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts.body rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts.result
      rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts.integrals := by
  let K := L.pow
  let fc := L.fn
  intro env hcs t hF
  simp [rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts,
    rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨N0, hi_n⟩ := hcs
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.csc_ne _ h
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 →
      d + c * I.sin (e + f * x) = (c + d * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have key := (hs.and h2).mono fun x ⟨hS, hP⟩ => by
    have hv : (I.sin (e + f * x)) = ((I.sin (e + f * x))⁻¹)⁻¹ := by simp [fc.csc_eq]
    rw [fc.csc_eq] at hP
    have hd := K.defined_of_eq_add_int N0 hP (show (N0 : 𝕜) + p = p + N0 by ring)
    have hk := J.inv _ _ (L.pow_neg_defined hd)
    rw [neg_neg, ← hv, L.pow_neg hd] at hk
    have hval : (P.pow (I.sin (e + f * x)) ((N0 : 𝕜) + p))⁻¹ = P.pow ((I.sin (e + f * x))⁻¹) ((N0 : 𝕜) + p) := by
      simpa only [inv_inv] using congrArg Inv.inv hk.2
    exact And.intro hk.1 (And.intro (L.pow_ne hk.1) hval)
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h3, h5, key] with x hS hA hB hK
      first
        | exact fc.csc_of _ hS
        | exact hA
        | exact hK.1
        | exact Or.inl hK.2.1
        | (rw [e1 x hS]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ hB) hS))
  have s0 := hs.self_of_nhds
  have hP := K.ne_zero _ _ h2.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0, K.pow_int]
  rw [key.self_of_nhds.2.2, K.pow_int]
  rw [fc.csc_eq] at hP
  simp only [fc.csc_eq] at ⊢
  rw [K.pow_eq_pow_mul_zpow N0 hP (show (N0 : 𝕜) + p = p + N0 by ring)]
  simp only [fc.csc_eq, mul_zpow, inv_zpow]
  field_simp [zpow_ne_zero N0 s0]

theorem rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts_holds_real : rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts.HoldsForAllExponents .real :=
  rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts_holds_of_laws FieldInterpretation.real PowerExtension.real InterpretationLaws.real (PowerIdentities.realWithHeads _)

theorem rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts_holds_complex : rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts_holds_of_laws FieldInterpretation.complex PowerExtension.complex InterpretationLaws.complex (PowerIdentities.complexWithHeads _)

/-- A constant-angle sample where the determinant vanishes and p = 1/2. -/
noncomputable def singleSineShiftSample {𝕜 : Type} [RCLike 𝕜] (s : String) : 𝕜 :=
  if s = "e" then (Real.pi / 2 : ℝ) else if s = "p" then 1 / 2 else if s = "f" || s = "b" || s = "d" then 0 else 1

theorem rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts_instance_real :
    let r := rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts
    let e := (singleSineShiftSample : String → ℝ)
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real e c) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
        (Function.update e "x" v) r.body := by
  have h : ∃ z : ℤ, (1 : ℝ) = z := ⟨1, by simp⟩
  simp [singleSineShiftSample, rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts, rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, RealFunctions.csc,
    PowerExtension.real, Real.sin_pi_div_two, intValue_real_one, h]

theorem rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts_instance_complex :
    let r := rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts
    let e := (singleSineShiftSample : String → ℂ)
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex e c) ∧
      ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
        (Function.update e "x" v) r.body := by
  have h : ∃ z : ℤ, (1 : ℂ) = z := ⟨1, by simp⟩
  simp [singleSineShiftSample, rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts, rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.csc,
    PowerExtension.complex, Real.sin_pi_div_two, ← Complex.ofReal_sin, intValue_complex_one, h]

theorem rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts_instance_real :
    let r := rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts
    let e := (singleSineShiftSample : String → ℝ)
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real e c) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
        (Function.update e "x" v) r.body := by
  have h : ∃ z : ℤ, (1 : ℝ) = z := ⟨1, by simp⟩
  simp [singleSineShiftSample, rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts, rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, RealFunctions.csc,
    PowerExtension.real, Real.sin_pi_div_two, intValue_real_one, h]

theorem rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts_instance_complex :
    let r := rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts
    let e := (singleSineShiftSample : String → ℂ)
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex e c) ∧
      ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
        (Function.update e "x" v) r.body := by
  have h : ∃ z : ℤ, (1 : ℂ) = z := ⟨1, by simp⟩
  simp [singleSineShiftSample, rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingWithIntegralShifts, rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.csc,
    PowerExtension.complex, Real.sin_pi_div_two, ← Complex.ofReal_sin, intValue_complex_one, h]

end OSR.Rubi
