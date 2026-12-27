module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter02.Section02_03.StatedRules001To035OfExpOfLinearOrBinomialInLinear
public import OSR.Rubi.Chapter02.Section02_03.StatedRules036To051OfExpOfLinearInLinearOrQuadratic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Rubi.Chapter02.Section02_03.Lemmas
import OSR.Toolkit.Exponential
import OSR.Toolkit.PolynomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: `F^u` without a condition on `F`

Rules #12, #27, #28, #30, and #39 of the release, and #11, #23, and #24 of the list.  The exponent `u` is
not constant near any point, so `F^u` has a value near a point only if `F` is positive over ℝ, or off the
negative real axis over ℂ.  A condition such as `F > 0` is not needed. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- If `F^(q v)` has a value near `t` and `q` is not constant there, then `F^p` has a value for every `p`,
and its derivative in `p` is `F^p ln F`. -/
def Section02_03.VaryingExponentImpliesExponentialBase (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop :=
  ∀ (F : 𝕜) (q : 𝕜 → 𝕜) (t : 𝕜), ContinuousAt q t → (∀ᶠ v in 𝓝 t, P.powDefined F (q v)) →
    (¬ ∀ᶠ v in 𝓝 t, q v = q t) → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p

theorem Section02_03.VaryingExponentImpliesExponentialBase.real : VaryingExponentImpliesExponentialBase FieldInterpretation.real PowerExtension.real := fun F q t hq h hc =>
  real_hasDerivAt_exponential_of_pos F ((real_powDefined_forall_or_exponent_eventually_constant F q t hq h).resolve_right hc).1

theorem Section02_03.VaryingExponentImpliesExponentialBase.complex : VaryingExponentImpliesExponentialBase FieldInterpretation.complex PowerExtension.complex := fun F q t hq h hc => by
  obtain ⟨h0, h1⟩ := (complex_powDefined_forall_or_exponent_eventually_constant F q t hq h).resolve_right hc
  exact ⟨h0, fun p => ⟨h1 p, (Complex.hasStrictDerivAt_const_cpow (Or.inl h0)).hasDerivAt⟩⟩

theorem Section02_03.not_eventually_constant_of_hasDerivAt_ne_zero {q : 𝕜 → 𝕜} {D t : 𝕜} (h : HasDerivAt q D t) (h0 : D ≠ 0) :
    ¬ ∀ᶠ v in 𝓝 t, q v = q t := fun hc =>
  h0 (h.unique ((hasDerivAt_const t (q t)).congr_of_eventuallyEq hc))

theorem Section02_03.add_one_ne_zero_of_lt_neg_one (irr : ∀ y : 𝕜, ¬I.lt y y) {m : 𝕜} (h : I.lt m (-1)) : m + 1 ≠ 0 := fun h0 =>
  irr (-1) (by rwa [eq_neg_of_add_eq_zero_left h0] at h)

theorem Section02_03.pow_ne_zero_of_int (K : PowerDerivativeLaws I P) {u n : 𝕜} (hu : u ≠ 0) (hn : ∃ k : ℤ, n = k) :
    P.pow u n ≠ 0 := by
  obtain ⟨k, rfl⟩ := hn
  rw [K.pow_int]
  exact zpow_ne_zero _ hu

/-- #12: integration by parts for `F^(a + b (c + d x)^n)`. -/
theorem rubi02_03Rule012ExpOfBinomialInLinearReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (hr : Section02_03.VaryingExponentImpliesExponentialBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule012ExpOfBinomialInLinearReduction.conditions
      rubi02_03Rule012ExpOfBinomialInLinearReduction.body
      rubi02_03Rule012ExpOfBinomialInLinearReduction.result rubi02_03Rule012ExpOfBinomialInLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule012ExpOfBinomialInLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨k, hk⟩, hn, hb, hd, -⟩ := hcs
  have hk : ∃ k : ℤ, n = k := ⟨k, (I.toInt?_eq _ _).1 hk⟩
  have hn : n ≠ 0 := fun h => irr 0 (h ▸ hn)
  obtain ⟨hC, hU⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  obtain ⟨hL, hD⟩ := hr F _ t (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a).continuousAt hU
    (Section02_03.not_eventually_constant_of_hasDerivAt_ne_zero (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a)
      (mul_ne_zero hb (div_ne_zero (mul_ne_zero (mul_ne_zero hn hd) (Section02_03.pow_ne_zero_of_int K hC0 hk)) hC0)))
  refine ⟨⟨hC, hU⟩, fun Φ h1 => ⟨⟨⟨⟨hC, hU⟩, Or.inl hd⟩, hL⟩, ?_⟩⟩
  refine ((((hasDerivAt_const_add_mul_variable c d t).mul (hasDerivAt_const_base_pow_comp hD
    (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  generalize P.pow F _ = U
  generalize P.pow (c + d * t) n = V
  generalize c + d * t = z at hC0 ⊢
  field_simp
  ring

/-- #11 of the list: integration by parts for `F^(a + b (c + d x)^n)`. -/
theorem rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy_holds_of_laws (K : PowerDerivativeLaws I P)
    (hr : Section02_03.VaryingExponentImpliesExponentialBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy.conditions
      rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy.body
      rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy.result rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨k, hk⟩, hn, hb, hd, -⟩ := hcs
  have hk : ∃ k : ℤ, n = k := ⟨k, (I.toInt?_eq _ _).1 hk⟩
  have hn : n ≠ 0 := fun h => irr 0 (h ▸ hn)
  obtain ⟨hC, hU⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  obtain ⟨hL, hD⟩ := hr F _ t (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a).continuousAt hU
    (Section02_03.not_eventually_constant_of_hasDerivAt_ne_zero (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a)
      (mul_ne_zero hb (div_ne_zero (mul_ne_zero (mul_ne_zero hn hd) (Section02_03.pow_ne_zero_of_int K hC0 hk)) hC0)))
  refine ⟨⟨hC, hU⟩, fun Φ h1 => ⟨⟨⟨⟨hC, hU⟩, Or.inl hd⟩, hL⟩, ?_⟩⟩
  refine ((((hasDerivAt_const_add_mul_variable c d t).mul (hasDerivAt_const_base_pow_comp hD
    (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  generalize P.pow F _ = U
  generalize P.pow (c + d * t) n = V
  generalize c + d * t = z at hC0 ⊢
  field_simp
  ring

/-- #27: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^2)`. -/
theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    (hr : Section02_03.VaryingExponentImpliesExponentialBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.conditions
      rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.body
      rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.result rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hm, hf, hb, hd, -⟩ := hcs
  have hm := Section02_03.add_one_ne_zero_of_lt_neg_one irr hm
  obtain ⟨hX, hU⟩ := hF
  obtain ⟨hL, hD⟩ := hr F (fun v => a + b * (c + d * v) ^ 2) t (by fun_prop) hU fun h =>
    mul_ne_zero hb (pow_ne_zero 2 hd) (leading_coefficient_eq_zero_of_eventually_const (a := a + b * c ^ 2) (b := 2 * b * c * d) (t := t)
      (h.mono fun v hv => (by ring : _ = a + b * (c + d * v) ^ 2).trans hv))
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hU⟩, hX.mono fun x h => K.defined_add_two h, hU⟩, fun Φ h1 h2 =>
    ⟨⟨⟨⟨hXi, hU⟩, Or.inl (by simp [hm, hf])⟩, hL, Or.inl (by simp [hm, hf])⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).const_mul f).mul (hasDerivAt_const_base_pow_comp hD
    (((hasDerivAt_linear_sq c d t).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _)).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_two m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize hz : e + f * t = z at hX0 ⊢
  field_simp
  subst hz
  push_cast
  ring

/-- #23 of the list: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^2)`. -/
theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    (hr : Section02_03.VaryingExponentImpliesExponentialBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy.conditions
      rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy.body
      rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy.result rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hm, hf, hb, hd, -⟩ := hcs
  have hm := Section02_03.add_one_ne_zero_of_lt_neg_one irr hm
  obtain ⟨hX, hU⟩ := hF
  obtain ⟨hL, hD⟩ := hr F (fun v => a + b * (c + d * v) ^ 2) t (by fun_prop) hU fun h =>
    mul_ne_zero hb (pow_ne_zero 2 hd) (leading_coefficient_eq_zero_of_eventually_const (a := a + b * c ^ 2) (b := 2 * b * c * d) (t := t)
      (h.mono fun v hv => (by ring : _ = a + b * (c + d * v) ^ 2).trans hv))
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hU⟩, hX.mono fun x h => K.defined_add_two h, hU⟩, fun Φ h1 h2 =>
    ⟨⟨⟨⟨hXi, hU⟩, Or.inl (by simp [hm, hf])⟩, hL, Or.inl (by simp [hm, hf])⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).const_mul f).mul (hasDerivAt_const_base_pow_comp hD
    (((hasDerivAt_linear_sq c d t).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _)).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_two m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize hz : e + f * t = z at hX0 ⊢
  field_simp
  subst hz
  push_cast
  ring

/-- #28: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^n)`. -/
theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (hr : Section02_03.VaryingExponentImpliesExponentialBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) (two : ¬I.lt 2 0) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction.conditions
      rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction.body
      rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction.result rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨k, hk⟩, hn, hm, hf, hb, hd, -⟩ := hcs
  have hk : ∃ k : ℤ, n = k := ⟨k, (I.toInt?_eq _ _).1 hk⟩
  have hn : n ≠ 0 := fun h => two (h ▸ hn)
  have hm := Section02_03.add_one_ne_zero_of_lt_neg_one irr hm
  obtain ⟨hX, hC, hU⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  obtain ⟨hL, hD⟩ := hr F _ t (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a).continuousAt hU
    (Section02_03.not_eventually_constant_of_hasDerivAt_ne_zero (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a)
      (mul_ne_zero hb (div_ne_zero (mul_ne_zero (mul_ne_zero hn hd) (Section02_03.pow_ne_zero_of_int K hC0 hk)) hC0)))
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hC.mono fun x h => K.defined_add_neg_one h⟩, hC, hU⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl (by simp [hm, hf])⟩, hL, Or.inl (by simp [hm, hf])⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).mul (hasDerivAt_const_base_pow_comp hD
    (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_neg_one n hC0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize P.pow (c + d * t) n = W
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

/-- #24 of the list: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^n)`. -/
theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy_holds_of_laws (K : PowerDerivativeLaws I P)
    (hr : Section02_03.VaryingExponentImpliesExponentialBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) (two : ¬I.lt 2 0) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy.conditions
      rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy.body
      rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy.result rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨k, hk⟩, hn, hm, hf, hb, hd, -⟩ := hcs
  have hk : ∃ k : ℤ, n = k := ⟨k, (I.toInt?_eq _ _).1 hk⟩
  have hn : n ≠ 0 := fun h => two (h ▸ hn)
  have hm := Section02_03.add_one_ne_zero_of_lt_neg_one irr hm
  obtain ⟨hX, hC, hU⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  obtain ⟨hL, hD⟩ := hr F _ t (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a).continuousAt hU
    (Section02_03.not_eventually_constant_of_hasDerivAt_ne_zero (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a)
      (mul_ne_zero hb (div_ne_zero (mul_ne_zero (mul_ne_zero hn hd) (Section02_03.pow_ne_zero_of_int K hC0 hk)) hC0)))
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hC.mono fun x h => K.defined_add_neg_one h⟩, hC, hU⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl (by simp [hm, hf])⟩, hL, Or.inl (by simp [hm, hf])⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).mul (hasDerivAt_const_base_pow_comp hD
    (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_neg_one n hC0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize P.pow (c + d * t) n = W
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

/-- #30: raising the exponent of `e + f x` beside `F^(a + b/(c + d x))`. -/
theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (hr : Section02_03.VaryingExponentImpliesExponentialBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction.conditions
      rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction.body
      rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction.result rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hm, hf, hb, hd, -⟩ := hcs
  have hm := Section02_03.add_one_ne_zero_of_lt_neg_one irr hm
  obtain ⟨hX, hC, hU⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have hC0 := ne t hC.self_of_nhds
  have hE := (((hasDerivAt_const_add_mul_variable c d t).inv hC0).const_mul b).const_add a
  obtain ⟨hL, hD⟩ := hr F _ t hE.continuousAt hU (Section02_03.not_eventually_constant_of_hasDerivAt_ne_zero hE
    (mul_ne_zero hb (div_ne_zero (neg_ne_zero.2 hd) (pow_ne_zero 2 hC0))))
  refine ⟨⟨⟨hXi, hC, hU⟩, hC.mono fun x h => Or.inl (pow_ne_zero 2 (ne x h))⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl (by simp [hm, hf])⟩, hL, Or.inl (by simp [hm, hf])⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).mul (hasDerivAt_const_base_pow_comp hD
    ((((hasDerivAt_const_add_mul_variable c d t).inv hC0).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

/-- #39: raising the exponent of `g + h x` beside `F^(e + f (a + b x)/(c + d x))`. -/
theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (hr : Section02_03.VaryingExponentImpliesExponentialBase I P) (irr : ∀ y : 𝕜, ¬I.lt y y) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction.conditions
      rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction.body
      rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction.result rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hbc, -, -, hm, hf, hf', -, hd, -⟩ := hcs
  have hm := Section02_03.add_one_ne_zero_of_lt_neg_one irr hm
  obtain ⟨hX, hC, hU⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have hC0 := ne t hC.self_of_nhds
  have hE := (((hasDerivAt_const_add_mul_variable a b t).const_mul f).mul
    ((hasDerivAt_const_add_mul_variable c d t).inv hC0)).const_add e
  obtain ⟨hL, hD⟩ := hr F _ t hE.continuousAt hU (Section02_03.not_eventually_constant_of_hasDerivAt_ne_zero hE (fun h0 => by
    have h2 : f * (b * c + -(a * d)) = 0 := by
      generalize hw : c + d * t = w at hC0 h0
      simp only [Pi.inv_apply, hw] at h0
      field_simp at h0
      subst hw
      linear_combination h0
    exact mul_ne_zero hf' hbc h2))
  refine ⟨⟨⟨hXi, hC, hU⟩, hC.mono fun x h => Or.inl (pow_ne_zero 2 (ne x h))⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl (by simp [hm, hf])⟩, hL, Or.inl (by simp [hm, hf])⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).mul (hasDerivAt_const_base_pow_comp hD
    ((((hasDerivAt_const_add_mul_variable a b t).const_mul f).mul
      ((hasDerivAt_const_add_mul_variable c d t).inv hC0)).const_add e))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [K.pow_add_one m hX0]
  generalize P.pow F _ = U
  generalize P.pow (g + h * t) m = V
  generalize g + h * t = z at hX0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  field_simp
  subst hw
  ring

theorem rubi02_03Rule012ExpOfBinomialInLinearReduction_holds_real : rubi02_03Rule012ExpOfBinomialInLinearReduction.HoldsForAllExponents .real :=
  rubi02_03Rule012ExpOfBinomialInLinearReduction_holds_of_laws PowerDerivativeLaws.real Section02_03.VaryingExponentImpliesExponentialBase.real (fun y => lt_irrefl y)

theorem rubi02_03Rule012ExpOfBinomialInLinearReduction_holds_complex : rubi02_03Rule012ExpOfBinomialInLinearReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  rubi02_03Rule012ExpOfBinomialInLinearReduction_holds_of_laws PowerDerivativeLaws.complex Section02_03.VaryingExponentImpliesExponentialBase.complex (fun y h => lt_irrefl _ h.2.2)

theorem rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy_holds_real : rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy.HoldsForAllExponents .real :=
  rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy_holds_of_laws PowerDerivativeLaws.real Section02_03.VaryingExponentImpliesExponentialBase.real (fun y => lt_irrefl y)

theorem rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy_holds_complex : rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy_holds_of_laws PowerDerivativeLaws.complex Section02_03.VaryingExponentImpliesExponentialBase.complex (fun y h => lt_irrefl _ h.2.2)

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_real : rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.HoldsForAllExponents .real :=
  rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_of_laws PowerDerivativeLaws.real Section02_03.VaryingExponentImpliesExponentialBase.real (fun y => lt_irrefl y)

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_off_all_cuts : rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.HoldsOffAllCuts .complex :=
  rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_of_laws PowerDerivativeLaws.complex Section02_03.VaryingExponentImpliesExponentialBase.complex (fun y h => lt_irrefl _ h.2.2)

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy_holds_real : rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy.HoldsForAllExponents .real :=
  rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy_holds_of_laws PowerDerivativeLaws.real Section02_03.VaryingExponentImpliesExponentialBase.real (fun y => lt_irrefl y)

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy_holds_off_all_cuts : rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy.HoldsOffAllCuts .complex :=
  rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy_holds_of_laws PowerDerivativeLaws.complex Section02_03.VaryingExponentImpliesExponentialBase.complex (fun y h => lt_irrefl _ h.2.2)

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction_holds_real : rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction.HoldsForAllExponents .real :=
  rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws PowerDerivativeLaws.real Section02_03.VaryingExponentImpliesExponentialBase.real (fun y => lt_irrefl y) (fun h => absurd h (by change ¬(2 : ℝ) < 0; norm_num))

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction_holds_complex : rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws PowerDerivativeLaws.complex Section02_03.VaryingExponentImpliesExponentialBase.complex (fun y h => lt_irrefl _ h.2.2) (fun h => absurd h.2.2 (by norm_num))

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy_holds_real : rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy.HoldsForAllExponents .real :=
  rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy_holds_of_laws PowerDerivativeLaws.real Section02_03.VaryingExponentImpliesExponentialBase.real (fun y => lt_irrefl y) (fun h => absurd h (by change ¬(2 : ℝ) < 0; norm_num))

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy_holds_complex : rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy_holds_of_laws PowerDerivativeLaws.complex Section02_03.VaryingExponentImpliesExponentialBase.complex (fun y h => lt_irrefl _ h.2.2) (fun h => absurd h.2.2 (by norm_num))

theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction_holds_real : rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction.HoldsForAllExponents .real :=
  rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws PowerDerivativeLaws.real Section02_03.VaryingExponentImpliesExponentialBase.real (fun y => lt_irrefl y)

theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction_holds_complex : rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction_holds_of_laws PowerDerivativeLaws.complex Section02_03.VaryingExponentImpliesExponentialBase.complex (fun y h => lt_irrefl _ h.2.2)

theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction_holds_real : rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction.HoldsForAllExponents .real :=
  rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction_holds_of_laws PowerDerivativeLaws.real Section02_03.VaryingExponentImpliesExponentialBase.real (fun y => lt_irrefl y)

theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction_holds_complex : rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["e", "f"] (by decide) <|
  rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction_holds_of_laws PowerDerivativeLaws.complex Section02_03.VaryingExponentImpliesExponentialBase.complex (fun y h => lt_irrefl _ h.2.2)

end

end OSR.Rubi
