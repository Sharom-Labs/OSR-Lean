module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_11.ProofsRules001To018
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Binomial phases in secant and cosecant integration by parts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- #17: the integer and order tests are not used in integration by parts. -/
def rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionWithWrittenDivisor : CalculusRule :=
  { rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate with
    id := "integration.rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionWithWrittenDivisor"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n"))
      (.app2 .add (.var "p") (.int (-1)))) (.int 0)] }

theorem rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionWithWrittenDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    :
    ReductionHoldsForAllExponents I P "x" rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionWithWrittenDivisor.conditions
      rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionWithWrittenDivisor.body
      rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionWithWrittenDivisor.result rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionWithWrittenDivisor.integrals := by
  intro env hcs t hF
  simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionWithWrittenDivisor, rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb, hn⟩, hp⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined x m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined x n := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .sec (a + b * P.pow x n) := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sec (a + b * P.pow x n)) p := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -n) :=
    (hb1.and hb2).mono fun x h => by
      simpa using (combine x m n (-1) h.1 h.2).1
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -n + 1) := hb5.mono fun x h => K.defined_add_one h
  have hb7 := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have h40 := K.ne_zero _ _ hb4.self_of_nhds
  have h0 : I.cos (a + b * P.pow t n) ≠ 0 := fun h => h40 (by simp [tri.2.1, h])
  have hd := (Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 a b (P.pow t n) h0).comp t
    (K.hasDerivAt_pow_div hb2.self_of_nhds)
  refine ((((K.hasDerivAt_pow_div hb6.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => I.fn .sec (a + b * P.pow v n)) hb7.self_of_nhds hd)).mul_const _).add
      (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  have hShift : P.pow t (m + -n) = P.pow t m * (P.pow t n)⁻¹ := by
    simpa using (combine t m n (-1) hb1.self_of_nhds hb2.self_of_nhds).2
  rw [K.pow_add_neg_one _ h40, K.pow_add_one _ ht, hShift]
  generalize P.pow (I.fn .sec (a + b * P.pow t n)) p = W
  have h3 : P.pow t n ≠ 0 := by
    have h := (combine t n n (-1) hb2.self_of_nhds hb2.self_of_nhds).2
    have hzero : P.pow t 0 = 1 := by simpa using K.pow_int t 0
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, add_neg_cancel, hzero] at h
    exact left_ne_zero_of_mul (h ▸ one_ne_zero)
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  generalize P.pow t n = T at *
  generalize hz : a + b * T = z at *
  have hden : n * T * p * b - n * T * b ≠ 0 := by
    rw [show n * T * p * b - n * T * b = b * n * T * (p + -1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb hn) h3) hp
  field_simp
  field_simp <;> ring


theorem rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionWithWrittenDivisor_holds_real : rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionWithWrittenDivisor.HoldsForAllExponents .real :=
  rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionWithWrittenDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int Toolkit.real_trig_derivatives Toolkit.real_trig_quotients


theorem rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionWithWrittenDivisor_holds_complex : rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionWithWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionWithWrittenDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients


/-- #18: the integer and order tests are not used in integration by parts. -/
def rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionWithWrittenDivisor : CalculusRule :=
  { rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate with
    id := "integration.rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionWithWrittenDivisor"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n"))
      (.app2 .add (.var "p") (.int (-1)))) (.int 0)] }

theorem rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionWithWrittenDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    :
    ReductionHoldsForAllExponents I P "x" rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionWithWrittenDivisor.conditions
      rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionWithWrittenDivisor.body
      rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionWithWrittenDivisor.result rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionWithWrittenDivisor.integrals := by
  intro env hcs t hF
  simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionWithWrittenDivisor, rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb, hn⟩, hp⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined x m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined x n := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (a + b * P.pow x n) := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .csc (a + b * P.pow x n)) p := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -n) :=
    (hb1.and hb2).mono fun x h => by
      simpa using (combine x m n (-1) h.1 h.2).1
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -n + 1) := hb5.mono fun x h => K.defined_add_one h
  have hb7 := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have h40 := K.ne_zero _ _ hb4.self_of_nhds
  have h0 : I.sin (a + b * P.pow t n) ≠ 0 := fun h => h40 (by simp [tri.2.2.1, h])
  have hd := (Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 a b (P.pow t n) h0).comp t
    (K.hasDerivAt_pow_div hb2.self_of_nhds)
  refine ((((K.hasDerivAt_pow_div hb6.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => I.fn .csc (a + b * P.pow v n)) hb7.self_of_nhds hd)).mul_const _).neg.add
      (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  have hShift : P.pow t (m + -n) = P.pow t m * (P.pow t n)⁻¹ := by
    simpa using (combine t m n (-1) hb1.self_of_nhds hb2.self_of_nhds).2
  rw [K.pow_add_neg_one _ h40, K.pow_add_one _ ht, hShift]
  generalize P.pow (I.fn .csc (a + b * P.pow t n)) p = W
  have h3 : P.pow t n ≠ 0 := by
    have h := (combine t n n (-1) hb2.self_of_nhds hb2.self_of_nhds).2
    have hzero : P.pow t 0 = 1 := by simpa using K.pow_int t 0
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, add_neg_cancel, hzero] at h
    exact left_ne_zero_of_mul (h ▸ one_ne_zero)
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  generalize P.pow t n = T at *
  generalize hz : a + b * T = z at *
  have hden : n * T * p * b - n * T * b ≠ 0 := by
    rw [show n * T * p * b - n * T * b = b * n * T * (p + -1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb hn) h3) hp
  field_simp
  field_simp <;> ring


theorem rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionWithWrittenDivisor_holds_real : rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionWithWrittenDivisor.HoldsForAllExponents .real :=
  rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionWithWrittenDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int Toolkit.real_trig_derivatives Toolkit.real_trig_quotients


theorem rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionWithWrittenDivisor_holds_complex : rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionWithWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionWithWrittenDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients


end OSR.Rubi
