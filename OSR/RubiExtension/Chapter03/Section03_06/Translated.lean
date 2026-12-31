module

public import OSR.RubiExtension.Chapter03.Section03_06.MobiusLogQuotient
import OSR.RubiExtension.Chapter03.Section03_06.MobiusStationary

@[expose] public section

namespace OSR.RubiExtension.Logarithms

theorem rubiExtension03_06MobiusLogQuotient_translated_real
    (a b c d e f k x : ℝ) (he : e = c - a) (hf : f = d - b)
    (hδ : mobiusDeterminant a b c d ≠ 0)
    (hu : 0 < mobiusLinear a b x / mobiusLinear c d x) (hv : 0 < 1 - mobiusLinear a b x / mobiusLinear c d x) :
    HasDerivAt (fun t => ((((-1 : ℝ) * k) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((a + (b * t)) * ((c + (d * t)))⁻¹))))) * ((((b * c) + ((-1 : ℝ) * (a * d))) * (Real.log ((a + (b * t)) * ((c + (d * t)))⁻¹))))⁻¹))
      ((k * ((((c + (d * x)) * (e + ((f : ℝ) * x))) * (Real.log ((a + (b * x)) * ((c + (d * x)))⁻¹))))⁻¹) + ((k * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((a + (b * x)) * ((c + (d * x)))⁻¹))))) * ((((a + (b * x)) * (c + (d * x))) * ((Real.log ((a + (b * x)) * ((c + (d * x)))⁻¹)) ^ (2 : ℕ))))⁻¹)) x := by
  subst e f
  have h := rubiExtension03_06MobiusLogQuotient_holds_real a b c d k x hδ hu hv
  convert h using 1
  · funext t
    simp [mobiusLinear, mobiusDeterminant, sub_eq_add_neg, div_eq_mul_inv, neg_mul]
  · simp only [mobiusLinear, sub_eq_add_neg, div_eq_mul_inv, neg_mul, one_mul]
    ring_nf

theorem rubiExtension03_06MobiusLogQuotient_translated_complex
    (a b c d e f k x : ℂ) (he : e = c - a) (hf : f = d - b)
    (hδ : mobiusDeterminant a b c d ≠ 0)
    (hu : mobiusLinear a b x / mobiusLinear c d x ∈ Complex.slitPlane) (hv : 1 - mobiusLinear a b x / mobiusLinear c d x ∈ Complex.slitPlane) :
    HasDerivAt (fun t => ((((-1 : ℂ) * k) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((a + (b * t)) * ((c + (d * t)))⁻¹))))) * ((((b * c) + ((-1 : ℂ) * (a * d))) * (Complex.log ((a + (b * t)) * ((c + (d * t)))⁻¹))))⁻¹))
      ((k * ((((c + (d * x)) * (e + ((f : ℂ) * x))) * (Complex.log ((a + (b * x)) * ((c + (d * x)))⁻¹))))⁻¹) + ((k * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((a + (b * x)) * ((c + (d * x)))⁻¹))))) * ((((a + (b * x)) * (c + (d * x))) * ((Complex.log ((a + (b * x)) * ((c + (d * x)))⁻¹)) ^ (2 : ℕ))))⁻¹)) x := by
  subst e f
  have h := rubiExtension03_06MobiusLogQuotient_holds_complex a b c d k x hδ hu hv
  convert h using 1
  · funext t
    simp [mobiusLinear, mobiusDeterminant, sub_eq_add_neg, div_eq_mul_inv, neg_mul]
  · simp only [mobiusLinear, sub_eq_add_neg, div_eq_mul_inv, neg_mul, one_mul]
    ring_nf

theorem rubiExtension03_06MobiusLogQuotientReciprocal_translated_real
    (a b c d e f k x : ℝ) (he : e = a - c) (hf : f = b - d)
    (hδ : mobiusDeterminant a b c d ≠ 0)
    (hu : 0 < mobiusLinear a b x / mobiusLinear c d x) (hv : 0 < 1 - mobiusLinear c d x / mobiusLinear a b x) :
    HasDerivAt (fun t => ((((-1 : ℝ) * k) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((c + (d * t)) * ((a + (b * t)))⁻¹))))) * ((((b * c) + ((-1 : ℝ) * (a * d))) * (Real.log ((a + (b * t)) * ((c + (d * t)))⁻¹))))⁻¹))
      ((((-1 : ℝ) * k) * ((((a + (b * x)) * (e + ((f : ℝ) * x))) * (Real.log ((a + (b * x)) * ((c + (d * x)))⁻¹))))⁻¹) + ((k * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((c + (d * x)) * ((a + (b * x)))⁻¹))))) * ((((a + (b * x)) * (c + (d * x))) * ((Real.log ((a + (b * x)) * ((c + (d * x)))⁻¹)) ^ (2 : ℕ))))⁻¹)) x := by
  subst e f
  have h := rubiExtension03_06MobiusLogQuotientReciprocal_holds_real a b c d k x hδ hu hv
  convert h using 1
  · funext t
    simp [mobiusLinear, mobiusDeterminant, sub_eq_add_neg, div_eq_mul_inv, neg_mul]
  · simp only [mobiusLinear, sub_eq_add_neg, div_eq_mul_inv, neg_mul, one_mul]
    ring_nf

theorem rubiExtension03_06MobiusLogQuotientReciprocal_translated_complex
    (a b c d e f k x : ℂ) (he : e = a - c) (hf : f = b - d)
    (hδ : mobiusDeterminant a b c d ≠ 0)
    (hu : mobiusLinear a b x / mobiusLinear c d x ∈ Complex.slitPlane) (hv : 1 - mobiusLinear c d x / mobiusLinear a b x ∈ Complex.slitPlane) :
    HasDerivAt (fun t => ((((-1 : ℂ) * k) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((c + (d * t)) * ((a + (b * t)))⁻¹))))) * ((((b * c) + ((-1 : ℂ) * (a * d))) * (Complex.log ((a + (b * t)) * ((c + (d * t)))⁻¹))))⁻¹))
      ((((-1 : ℂ) * k) * ((((a + (b * x)) * (e + ((f : ℂ) * x))) * (Complex.log ((a + (b * x)) * ((c + (d * x)))⁻¹))))⁻¹) + ((k * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((c + (d * x)) * ((a + (b * x)))⁻¹))))) * ((((a + (b * x)) * (c + (d * x))) * ((Complex.log ((a + (b * x)) * ((c + (d * x)))⁻¹)) ^ (2 : ℕ))))⁻¹)) x := by
  subst e f
  have h := rubiExtension03_06MobiusLogQuotientReciprocal_holds_complex a b c d k x hδ hu hv
  convert h using 1
  · funext t
    simp [mobiusLinear, mobiusDeterminant, sub_eq_add_neg, div_eq_mul_inv, neg_mul]
  · simp only [mobiusLinear, sub_eq_add_neg, div_eq_mul_inv, neg_mul, one_mul]
    ring_nf

theorem rubiExtension03_06MobiusLogQuotientStationary_translated_real
    (a b c d e f k x : ℝ) (he : e = c - a) (hf : f = d - b)
    (hd : d ≠ 0) (hδ : mobiusDeterminant a b c d = 0) (hB : mobiusLinear c d x ≠ 0)
    (hr : 0 < b/d) (hv : 0 < 1 - b/d) :
    HasDerivAt (fun t => (((-1 : ℝ) * ((k * ((((1 : ℝ) + ((-1 : ℝ) * (b * (d)⁻¹))) * (Real.log (b * (d)⁻¹))))⁻¹) + ((k * (Real.log ((1 : ℝ) + ((-1 : ℝ) * (b * (d)⁻¹))))) * (((b * (d)⁻¹) * ((Real.log (b * (d)⁻¹)) ^ (2 : ℕ))))⁻¹))) * ((d * (c + (d * t))))⁻¹))
      ((k * ((((c + (d * x)) * (e + ((f : ℝ) * x))) * (Real.log ((a + (b * x)) * ((c + (d * x)))⁻¹))))⁻¹) + ((k * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((a + (b * x)) * ((c + (d * x)))⁻¹))))) * ((((a + (b * x)) * (c + (d * x))) * ((Real.log ((a + (b * x)) * ((c + (d * x)))⁻¹)) ^ (2 : ℕ))))⁻¹)) x := by
  subst e f
  have h₁ : b/d ≠ 1 := fun h => hv.ne' (by rw [h, sub_self])
  have h := mobius_stationary_direct Real.log a b c d k x hd hδ hB hr.ne' h₁ (real_log_nonzero_of_pos hr h₁)
  convert h using 1
  · funext t
    simp only [mobiusLinear, sub_eq_add_neg, div_eq_mul_inv, neg_mul, one_mul]
  · simp only [mobiusLinear, sub_eq_add_neg, div_eq_mul_inv, neg_mul, one_mul]
    ring_nf

theorem rubiExtension03_06MobiusLogQuotientStationary_translated_complex
    (a b c d e f k x : ℂ) (he : e = c - a) (hf : f = d - b)
    (hd : d ≠ 0) (hδ : mobiusDeterminant a b c d = 0) (hB : mobiusLinear c d x ≠ 0)
    (hr : b/d ≠ 0) (hv : 1 - b/d ≠ 0) :
    HasDerivAt (fun t => (((-1 : ℂ) * ((k * ((((1 : ℂ) + ((-1 : ℂ) * (b * (d)⁻¹))) * (Complex.log (b * (d)⁻¹))))⁻¹) + ((k * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (b * (d)⁻¹))))) * (((b * (d)⁻¹) * ((Complex.log (b * (d)⁻¹)) ^ (2 : ℕ))))⁻¹))) * ((d * (c + (d * t))))⁻¹))
      ((k * ((((c + (d * x)) * (e + ((f : ℂ) * x))) * (Complex.log ((a + (b * x)) * ((c + (d * x)))⁻¹))))⁻¹) + ((k * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((a + (b * x)) * ((c + (d * x)))⁻¹))))) * ((((a + (b * x)) * (c + (d * x))) * ((Complex.log ((a + (b * x)) * ((c + (d * x)))⁻¹)) ^ (2 : ℕ))))⁻¹)) x := by
  subst e f
  have h₁ : b/d ≠ 1 := fun h => hv (by rw [h, sub_self])
  have h := mobius_stationary_direct Complex.log a b c d k x hd hδ hB hr h₁ (complex_log_nonzero_of_ne hr h₁)
  convert h using 1
  · funext t
    simp only [mobiusLinear, sub_eq_add_neg, div_eq_mul_inv, neg_mul, one_mul]
  · simp only [mobiusLinear, sub_eq_add_neg, div_eq_mul_inv, neg_mul, one_mul]
    ring_nf

theorem rubiExtension03_06MobiusLogQuotientStationaryReciprocal_translated_real
    (a b c d e f k x : ℝ) (he : e = a - c) (hf : f = b - d)
    (hd : d ≠ 0) (hδ : mobiusDeterminant a b c d = 0) (hB : mobiusLinear c d x ≠ 0)
    (hr : 0 < b/d) (hv : 0 < 1 - (b/d)⁻¹) :
    HasDerivAt (fun t => (((-1 : ℝ) * ((((-1 : ℝ) * k) * ((((b * (d)⁻¹) * ((b * (d)⁻¹) + ((-1 : ℝ) * (1 : ℝ)))) * (Real.log (b * (d)⁻¹))))⁻¹) + ((k * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((1 : ℝ) * ((b * (d)⁻¹))⁻¹))))) * (((b * (d)⁻¹) * ((Real.log (b * (d)⁻¹)) ^ (2 : ℕ))))⁻¹))) * ((d * (c + (d * t))))⁻¹))
      ((((-1 : ℝ) * k) * ((((a + (b * x)) * (e + ((f : ℝ) * x))) * (Real.log ((a + (b * x)) * ((c + (d * x)))⁻¹))))⁻¹) + ((k * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((c + (d * x)) * ((a + (b * x)))⁻¹))))) * ((((a + (b * x)) * (c + (d * x))) * ((Real.log ((a + (b * x)) * ((c + (d * x)))⁻¹)) ^ (2 : ℕ))))⁻¹)) x := by
  subst e f
  have h₁ : b/d ≠ 1 := fun h => hv.ne' (by rw [h, inv_one, sub_self])
  have h := mobius_stationary_reciprocal Real.log a b c d k x hd hδ hB hr.ne' h₁ (real_log_nonzero_of_pos hr h₁)
  convert h using 1
  · funext t
    simp only [mobiusLinear, sub_eq_add_neg, div_eq_mul_inv, neg_mul, one_mul]
  · simp only [mobiusLinear, sub_eq_add_neg, div_eq_mul_inv, neg_mul, one_mul]
    ring_nf

theorem rubiExtension03_06MobiusLogQuotientStationaryReciprocal_translated_complex
    (a b c d e f k x : ℂ) (he : e = a - c) (hf : f = b - d)
    (hd : d ≠ 0) (hδ : mobiusDeterminant a b c d = 0) (hB : mobiusLinear c d x ≠ 0)
    (hr : b/d ≠ 0) (hv : 1 - (b/d)⁻¹ ≠ 0) :
    HasDerivAt (fun t => (((-1 : ℂ) * ((((-1 : ℂ) * k) * ((((b * (d)⁻¹) * ((b * (d)⁻¹) + ((-1 : ℂ) * (1 : ℂ)))) * (Complex.log (b * (d)⁻¹))))⁻¹) + ((k * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((1 : ℂ) * ((b * (d)⁻¹))⁻¹))))) * (((b * (d)⁻¹) * ((Complex.log (b * (d)⁻¹)) ^ (2 : ℕ))))⁻¹))) * ((d * (c + (d * t))))⁻¹))
      ((((-1 : ℂ) * k) * ((((a + (b * x)) * (e + ((f : ℂ) * x))) * (Complex.log ((a + (b * x)) * ((c + (d * x)))⁻¹))))⁻¹) + ((k * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((c + (d * x)) * ((a + (b * x)))⁻¹))))) * ((((a + (b * x)) * (c + (d * x))) * ((Complex.log ((a + (b * x)) * ((c + (d * x)))⁻¹)) ^ (2 : ℕ))))⁻¹)) x := by
  subst e f
  have h₁ : b/d ≠ 1 := fun h => hv (by rw [h, inv_one, sub_self])
  have h := mobius_stationary_reciprocal Complex.log a b c d k x hd hδ hB hr h₁ (complex_log_nonzero_of_ne hr h₁)
  convert h using 1
  · funext t
    simp only [mobiusLinear, sub_eq_add_neg, div_eq_mul_inv, neg_mul, one_mul]
  · simp only [mobiusLinear, sub_eq_add_neg, div_eq_mul_inv, neg_mul, one_mul]
    ring_nf

end OSR.RubiExtension.Logarithms
