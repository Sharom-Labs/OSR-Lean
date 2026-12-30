module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

/-! # Constant-coefficient dispatch for the aligned quadratic family

When `g=0`, the written radical and logarithm are constant; the released
monomial rules act on their actual value. Constant heads do not need to be
differentiated. -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

private theorem const_monomial {K : Type} [NontriviallyNormedField K] [CharZero K]
    (k x : K) (m : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) (hm : m ≠ -1) :
    HasDerivAt (fun t => k*t^(m+1)/((m : K)+1)) (k*x^m) x := by
  have h := ((hasDerivAt_zpow (m+1) x (hx.imp_right (by omega))).const_mul k).div_const ((m : K)+1)
  apply h.congr_deriv
  rw [add_sub_cancel_right, Int.cast_add, Int.cast_one]
  have e : (m : K)+1 ≠ 0 := by
    exact_mod_cast (show m+1 ≠ 0 by omega)
  field_simp

/-- Q0 over the reals: the constant radical and logarithm leave a monomial. -/
theorem constantQuadratic_monomial_real (a b c d f p r x : ℝ) (m : ℤ)
    (hx : x ≠ 0 ∨ 0 ≤ m) (hm : m ≠ -1) :
    let k := PowerExtension.real.pow f r * logFactor PowerExtension.real Real.log a b c d f 0 p x
    HasDerivAt (fun t => k*t^(m+1)/((m : ℝ)+1))
      (weight PowerExtension.real f 0 r m x * logFactor PowerExtension.real Real.log a b c d f 0 p x) x := by
  dsimp [weight, quadratic]
  simp only [zero_mul, add_zero]
  convert const_monomial (PowerExtension.real.pow f r * logFactor PowerExtension.real Real.log a b c d f 0 p x) x m hx hm using 1
  ring

/-- Q0 over the complexes: principal values of stationary heads stay constant. -/
theorem constantQuadratic_monomial_complex (a b c d f p r x : ℂ) (m : ℤ)
    (hx : x ≠ 0 ∨ 0 ≤ m) (hm : m ≠ -1) :
    let k := PowerExtension.complex.pow f r * logFactor PowerExtension.complex Complex.log a b c d f 0 p x
    HasDerivAt (fun t => k*t^(m+1)/((m : ℂ)+1))
      (weight PowerExtension.complex f 0 r m x * logFactor PowerExtension.complex Complex.log a b c d f 0 p x) x := by
  dsimp [weight, quadratic]
  simp only [zero_mul, add_zero]
  convert const_monomial (PowerExtension.complex.pow f r * logFactor PowerExtension.complex Complex.log a b c d f 0 p x) x m hx hm using 1
  ring

/-- Q0 at the pole exponent, retaining the absolute value on the real line. -/
theorem constantQuadratic_reciprocal_real (k x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t => k*Real.log |t|) (k*x^(-1:ℤ)) x := by
  simpa only [Real.log_abs, zpow_neg_one] using (Real.hasDerivAt_log hx).const_mul k

/-- Q0 at the pole exponent, anchored at a point with a defined local logarithm. -/
theorem constantQuadratic_reciprocal_complex (k x x₀ : ℂ) (h : x/x₀ ∈ Complex.slitPlane) :
    HasDerivAt (fun t => k*Complex.log (t/x₀)) (k*x^(-1:ℤ)) x := by
  have hn := Complex.slitPlane_ne_zero h
  have h := ((Complex.hasDerivAt_log h).comp x ((hasDerivAt_id' x).div_const x₀)).const_mul k
  apply h.congr_deriv
  rw [zpow_neg_one]
  obtain ⟨hx,hx₀⟩ := div_ne_zero_iff.1 hn
  field_simp

open Filter Topology in
/-- The real double zero of the homogeneous radicand. The displayed weight
is what a positive odd root power gives, up to its constant factor. -/
theorem homogeneous_double_zero_real (K x : ℝ) (m k : ℕ) (hk : k ≠ 0) :
    HasDerivAt (fun t => K*t^(m+1)*|t|^k/((m : ℝ)+k+1)) (K*x^m*|x|^k) x := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hn : 0 < (m : ℝ)+k+1 := by positivity
  obtain rfl | hx := eq_or_ne x 0
  · simp only [abs_zero, zero_pow hk, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    let B := fun t : ℝ => K*t^m*|t|^k/((m : ℝ)+k+1)
    have hc : Continuous B := by unfold B; fun_prop
    have hb : B 0 = 0 := by simp [B, hk]
    have h := (hc.continuousAt (x := 0)).continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
    change Tendsto B (𝓝[≠] 0) (𝓝 (B 0)) at h
    rw [hb] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp only [zero_add, pow_succ _ m, Nat.succ_eq_add_one, zero_mul, zero_div,
      sub_zero, smul_eq_mul, B]
    field_simp; simp; ring
  · have dh : HasDerivAt (fun t : ℝ => |t|) (|x|/x) x := by
      rcases lt_or_gt_of_ne hx with h | h
      · simpa [abs_of_neg h, h.ne, neg_div] using hasDerivAt_abs_neg h
      · simpa [abs_of_pos h, h.ne'] using hasDerivAt_abs_pos h
    have h := (((((hasDerivAt_id' x).pow (m+1)).const_mul K).mul (dh.pow k)).div_const
      ((m : ℝ)+k+1))
    apply h.congr_deriv
    rcases k with _ | k
    · contradiction
    simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right,
      Nat.succ_sub_one, mul_one, Pi.pow_apply, Pi.mul_apply, pow_succ _ m, pow_succ |x| k]
    field_simp
    ring

/-! For an erased or stationary logarithm the released constant-multiple rule
uses the bare weight. These are derivative identities, not assertions that
an undefined written source subexpression has acquired a value. -/

/-- The real coefficient of the logarithm has been erased. -/
theorem zeroLogCoefficient_real (a c d f g p r x : ℝ) (m : ℤ) (J : ℝ → ℝ)
    (hJ : HasDerivAt J (weight PowerExtension.real f g r m x) x) :
    HasDerivAt (fun t => a*J t)
      (weight PowerExtension.real f g r m x *
        logFactor PowerExtension.real Real.log a 0 c d f g p x) x := by
  simpa [logFactor, mul_comm] using hJ.const_mul a

/-- The complex coefficient of the logarithm has been erased. -/
theorem zeroLogCoefficient_complex (a c d f g p r x : ℂ) (m : ℤ) (J : ℂ → ℂ)
    (hJ : HasDerivAt J (weight PowerExtension.complex f g r m x) x) :
    HasDerivAt (fun t => a*J t)
      (weight PowerExtension.complex f g r m x *
        logFactor PowerExtension.complex Complex.log a 0 c d f g p x) x := by
  simpa [logFactor, mul_comm] using hJ.const_mul a

/-- The zero power leaves a constant real logarithm. -/
theorem zeroLogExponent_real (a b c d f g r x : ℝ) (m : ℤ) (J : ℝ → ℝ)
    (hJ : HasDerivAt J (weight PowerExtension.real f g r m x) x) :
    HasDerivAt (fun t => (a+b*Real.log c)*J t)
      (weight PowerExtension.real f g r m x *
        logFactor PowerExtension.real Real.log a b c d f g 0 x) x := by
  simpa [logFactor, logArgument, PowerExtension.real, mul_comm] using hJ.const_mul (a+b*Real.log c)

/-- The zero power leaves a constant complex logarithm; its argument need
not be off the slit because no derivative of that logarithm is taken. -/
theorem zeroLogExponent_complex (a b c d f g r x : ℂ) (m : ℤ) (J : ℂ → ℂ)
    (hJ : HasDerivAt J (weight PowerExtension.complex f g r m x) x) :
    HasDerivAt (fun t => (a+b*Complex.log c)*J t)
      (weight PowerExtension.complex f g r m x *
        logFactor PowerExtension.complex Complex.log a b c d f g 0 x) x := by
  simpa [logFactor, logArgument, PowerExtension.complex, mul_comm] using hJ.const_mul (a+b*Complex.log c)

end OSR.RubiExtension.Logarithms
