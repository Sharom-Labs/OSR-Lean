module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace OSR.Toolkit

/-- Both real bases are positive at any defined point with nonintegral exponents.
The integer part may be extracted from either scalar, even when both are negative. -/
theorem scalar_multiple_powers_real {a b m n v : ℝ} (k : ℤ)
    (ha : 0 < a * v) (hb : 0 < b * v) :
    let C := b ^ k * (b * v) ^ (n - (k : ℝ)) / (a ^ k * (a * v) ^ (n - (k : ℝ)))
    0 < b / a ∧ C = (b / a) ^ n ∧ C * (a * v) ^ (m + n) = (a * v) ^ m * (b * v) ^ n := by
  have a0 := left_ne_zero_of_mul ha.ne'
  have hv := right_ne_zero_of_mul ha.ne'
  have e : b / a * (a * v) = b * v := by field_simp
  have q : 0 < b / a := pos_of_mul_pos_left (e ▸ hb) ha.le
  have hC : b ^ k * (b * v) ^ (n - (k : ℝ)) / (a ^ k * (a * v) ^ (n - (k : ℝ))) = (b / a) ^ n := by
    nth_rw 1 [← e]
    rw [Real.mul_rpow q.le ha.le]
    rw [show (b / a) ^ n = (b / a) ^ ((k : ℝ) + (n - k)) by congr 1; ring,
      Real.rpow_add q, Real.rpow_intCast, div_zpow]
    field_simp [(Real.rpow_pos_of_pos ha _).ne']
  refine ⟨q, hC, ?_⟩
  rw [hC, Real.rpow_add ha, ← e, Real.mul_rpow q.le ha.le]
  ring

/-- A positive real scaling never crosses the cut of the principal logarithm,
so two complex powers with those scaled bases combine with one constant factor. -/
theorem scalar_multiple_powers_complex {u m n : ℂ} {q : ℝ} (hq : 0 < q) (hu : u ≠ 0) :
    (q : ℂ) ^ n * u ^ (m + n) = u ^ m * ((q : ℂ) * u) ^ n := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have qpow : ((q : ℂ) * u) ^ n = (q : ℂ) ^ n * u ^ n := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hq' hu), Complex.cpow_def_of_ne_zero hq',
      Complex.cpow_def_of_ne_zero hu, Complex.log_ofReal_mul hq hu, ← Complex.ofReal_log hq.le,
      add_mul, Complex.exp_add]
  rw [qpow, Complex.cpow_add _ _ hu]
  ring

end OSR.Toolkit
