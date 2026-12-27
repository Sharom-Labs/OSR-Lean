module

public import OSR.Toolkit.EqualValues
public import OSR.Toolkit.Statements
import OSR.FractionalPower.InverseFunctions
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.InverseHyperbolicTangent

@[expose] public section
noncomputable section

/-! # Section 7.3: derivatives of `artanh`, `artanh` as a logarithm, and `exp(n artanh(a x))` -/

namespace OSR.Rubi.Section07_03

section
open OSR OSR.Calculus Filter Topology
variable {K:Type} [NontriviallyNormedField K] (I:FieldInterpretation K) (E:String → K)

theorem equalValuesWhereDefined_arctanh : Toolkit.EqualValuesWhereDefined I E (Toolkit.hyperbolicArctangentExpression Toolkit.reciprocalOfCTimesXPowerN) (Toolkit.hyperbolicArctangentExpression Toolkit.xPowerNegativeNOverC) := by
  rintro ⟨hl,hd⟩
  obtain ⟨hr,eq⟩ := Toolkit.equalValuesWhereDefined_reciprocalOfCTimesXPowerN I E hl
  exact ⟨⟨hr,eq ▸ hd⟩,congrArg (I.fn .arctanh) eq⟩

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- `artanh (c x)` has derivative `c / (1 - c^2 x^2)` on `|c x| < 1`. -/
theorem hasDerivAt_artanh_mul {c t : ℝ} (h1 : -1 < c * t) (h2 : c * t < 1) :
    HasDerivAt (fun w => Real.artanh (c * w)) (c * (1 - c ^ 2 * t ^ 2)⁻¹) t := by
  have h := (Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t
    ((hasDerivAt_id' t).const_mul c)
  refine h.congr_deriv ?_
  rw [mul_pow]; ring

/-- `artanh (1/(c x))` has derivative `c / (1 - c^2 x^2)` on `|c x| > 1`. -/
theorem hasDerivAt_artanh_inv {c t : ℝ} (hct : c * t ≠ 0) (h1 : -1 < (c * t)⁻¹)
    (h2 : (c * t)⁻¹ < 1) :
    HasDerivAt (fun w => Real.artanh (c * w)⁻¹) (c * (1 - c ^ 2 * t ^ 2)⁻¹) t := by
  have h := (Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t
    (((hasDerivAt_id' t).const_mul c).inv hct)
  refine h.congr_deriv ?_
  have hy2 : ((c * t)⁻¹) ^ 2 < 1 := by nlinarith
  have hm : (c * t) ^ 2 * ((c * t)⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hct, one_pow]
  have hgt : 1 < (c * t) ^ 2 := by nlinarith [sq_nonneg ((c * t)⁻¹)]
  have hD2 : 1 - (c * t) ^ 2 ≠ 0 := by linarith
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hct
  have ht0 : t ≠ 0 := right_ne_zero_of_mul hct
  have hD2' : 1 - c ^ 2 * t ^ 2 ≠ 0 := by rwa [mul_pow] at hD2
  have h3 : 1 - ((c * t)⁻¹) ^ 2 = -(1 - (c * t) ^ 2) / (c * t) ^ 2 := by
    field_simp
    ring
  rw [h3, ← mul_pow]
  field_simp

/-- On `|c x| < 1` or `|c x| > 1`, `1 - c^2 x^2 ≠ 0`. -/
theorem one_sub_mul_sq_ne_zero {c t : ℝ} (h1 : -1 < c * t) (h2 : c * t < 1) :
    1 - c ^ 2 * t ^ 2 ≠ 0 := by
  rw [← mul_pow]; exact (sub_pos.mpr (by nlinarith)).ne'

theorem one_sub_mul_sq_ne_zero_of_inv_lt_one {c t : ℝ} (hct : c * t ≠ 0) (h1 : -1 < (c * t)⁻¹)
    (h2 : (c * t)⁻¹ < 1) : 1 - c ^ 2 * t ^ 2 ≠ 0 := by
  have hy2 : ((c * t)⁻¹) ^ 2 < 1 := by nlinarith
  have hm : (c * t) ^ 2 * ((c * t)⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hct, one_pow]
  have hgt : 1 < (c * t) ^ 2 := by nlinarith [sq_nonneg ((c * t)⁻¹)]
  rw [← mul_pow]; linarith

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem real_interpretation_ln_eq_log (u : ℝ) : FieldInterpretation.real.ln u = Real.log u := rfl

theorem real_lnDefined_iff_pos (u : ℝ) : FieldInterpretation.real.lnDefined u ↔ 0 < u := Iff.rfl

theorem artanh_eq_log_sub_log_of_mem_Ioo {u : ℝ} (h : -1 < u ∧ u < 1) :
    Real.artanh u = 2⁻¹ * Real.log (1 + u) + -(2⁻¹ * Real.log (1 + -u)) := by
  have h1 : 0 < 1 + u := by linarith [h.1]
  have h2 : 0 < 1 + -u := by linarith [h.2]
  rw [Real.artanh, Real.log_sqrt (by rw [sub_eq_add_neg]; positivity), sub_eq_add_neg,
    Real.log_div h1.ne' h2.ne']
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `exp (n artanh u)` as a product of powers of `1 + u` and `1 - u`. -/
theorem exp_mul_artanh_eq_rpow_div_rpow {u : ℝ} (n : ℝ) (h1 : 0 < 1 + u) (h2 : 0 < 1 + -u) :
    Real.exp (n * Real.artanh u) = (1 + u) ^ (n * 2⁻¹) * ((1 + -u) ^ (n * 2⁻¹))⁻¹ := by
  have e : Real.artanh u = (Real.log (1 + u) - Real.log (1 + -u)) * 2⁻¹ := by
    rw [Real.artanh, Real.log_sqrt (by rw [sub_eq_add_neg]; positivity), sub_eq_add_neg,
      Real.log_div h1.ne' h2.ne']
    ring
  rw [e, Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

theorem one_add_pos_and_one_sub_pos_of_mem_Ioo {u : ℝ} (h : -1 < u ∧ u < 1) : 0 < 1 + u ∧ 0 < 1 + -u :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

theorem one_sub_sq_mul_sq_eq_mul (a x : ℝ) : 1 + -(a ^ 2 * x ^ 2) = (1 + a * x) * (1 + -(a * x)) := by ring

theorem mul_ne_zero_of_inv_defined {a x : ℝ} (h : ¬a = 0 ∧ ¬x = 0 ∨
    (0 < a * x ∨ a * x ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) : a * x ≠ 0 :=
  h.elim (fun h => mul_ne_zero h.1 h.2) fun h => h.elim (fun h => h.ne') fun h => h.1

theorem hasDerivAt_exp_mul_artanh_inv {a t : ℝ} (n : ℝ) (h0 : a * t ≠ 0)
    (h : -1 < (a * t)⁻¹ ∧ (a * t)⁻¹ < 1) :
    HasDerivAt (fun v => Real.exp (n * Real.artanh (a * v)⁻¹))
      (Real.exp (n * Real.artanh (a * t)⁻¹) * (-(n * a) * ((a * t) ^ 2 - 1)⁻¹)) t := by
  have hi : HasDerivAt (fun v => (a * v)⁻¹) (-a / (a * t) ^ 2) t := by
    simpa using ((hasDerivAt_id' t).const_mul a).fun_inv h0
  have hb := InverseFunctionDerivativeLaws.real.arctanh _ h
  have hd := ((hb.comp t hi).const_mul n).exp
  refine hd.congr_deriv ?_
  have h2 := (Toolkit.sq_sub_one_pos_of_inv_mem_Ioo h0 h).ne'
  have h3 := InverseFunctionDerivativeLaws.real.arctanh_ne _ h
  change Real.exp (n * Real.artanh (a * t)⁻¹) * _ = _
  generalize Real.artanh (a * t)⁻¹ = X
  congr 1
  generalize a * t = w at *
  have e : 1 - w⁻¹ ^ 2 = (w ^ 2 - 1) * (w ^ 2)⁻¹ := by field_simp
  rw [e]
  field_simp

theorem ne_intCast_of_toInt_ne_some {n : ℝ} (h : ∀ x : ℤ, ¬FieldInterpretation.real.toInt? n = some x) (k : ℤ) : n ≠ k :=
  fun e => h k ((FieldInterpretation.real.toInt?_eq _ _).2 e)

end

end OSR.Rubi.Section07_03
