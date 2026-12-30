module

public import OSR.RubiExtension.Chapter03.Section03_04.ConstantQuadratic
import OSR.RubiExtension.Chapter03.Section03_04.FirstOrderResonance
public import OSR.RubiExtension.Chapter03.Section03_04.OddOrderCoverage
import OSR.RubiExtension.Chapter03.Section03_04.RealWorkPrimitiveCoverage
import OSR.Toolkit.IntegerPowers
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public noncomputable section

/-! # Stationary logarithms at zeros of an algebraic weight

A closed nonnegative integer power keeps its polynomial meaning at zero.
The real homogeneous radical also has a continuous value through its
double zero. These are released bare-weight routes after removing the
constant log; neither route differentiates a logarithm on its cut. -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower
open scoped BigOperators

/-- The released monomial primitive, with a fixed local logarithm at order
`-1`. The log chart is unused at every other order. -/
def stationaryMonomial {K : Type} [Field K] (ell : K → K) (m : ℤ) (t : K) : K :=
  if m = -1 then ell t else t^(m+1)/((m : K)+1)

private theorem stationaryMonomial_deriv {K : Type} [NontriviallyNormedField K] [CharZero K]
    {ell : K → K} {x : K} (hLog : x ≠ 0 → HasDerivAt ell x⁻¹ x)
    (m : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) : HasDerivAt (stationaryMonomial ell m) (x^m) x := by
  by_cases hm : m = -1
  · subst m
    have hx₀ := hx.resolve_right (by decide)
    have he : stationaryMonomial ell (-1) = ell := by funext t; simp [stationaryMonomial]
    rw [he, zpow_neg_one]
    exact hLog hx₀
  · have hd := ((hasDerivAt_zpow (m+1) x (hx.imp_right (by omega))).div_const ((m : K)+1))
    have hn : (m : K)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
    have he : stationaryMonomial ell m = fun t => t^(m+1)/((m : K)+1) := by
      funext t; simp [stationaryMonomial,hm]
    rw [he]
    apply hd.congr_deriv
    rw [add_sub_cancel_right, Int.cast_add, Int.cast_one]
    field_simp

/-- Expansion of the nonnegative quadratic power into bare monomials, all
in the original variable. This is the binomial expansion used before
applying the released individual monomial rules. -/
def stationaryPolynomialPrimitive {K : Type} [Field K] (ell : K → K) (a f g : K)
    (m : ℤ) (n : ℕ) (t : K) : K :=
  ∑ j ∈ Finset.range (n+1), (a*g^j*f^(n-j)*n.choose j)*stationaryMonomial ell (m+(2*j : ℕ)) t

private theorem stationaryPolynomial_deriv {K : Type} [NontriviallyNormedField K] [CharZero K]
    {ell : K → K} {x : K} (hLog : x ≠ 0 → HasDerivAt ell x⁻¹ x)
    (a f g : K) (m : ℤ) (n : ℕ) (hx : x ≠ 0 ∨ 0 ≤ m) :
    HasDerivAt (stationaryPolynomialPrimitive ell a f g m n) (a*x^m*(quadratic f g x)^n) x := by
  have d (j : ℕ) (_ : j ∈ Finset.range (n+1)) :=
    (stationaryMonomial_deriv hLog (m+(2*j : ℕ)) (hx.imp_right (by omega))).const_mul
      (a*g^j*f^(n-j)*n.choose j)
  apply (HasDerivAt.fun_sum (u := Finset.range (n+1)) d).congr_deriv
  unfold quadratic
  rw [add_comm f, (Commute.all (g*x^2) f).add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [OSR.Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg x m (2*j) hx, mul_pow, ← pow_mul]
  ring

/-- Real algebraic weights retain regular zeros when the log factor is
stationary. The possible Laurent term uses `Log[Abs[x]]`. -/
theorem stationary_polynomial_quadratic_real (a f g x : ℝ) (m : ℤ) (n : ℕ)
    (hx : x ≠ 0 ∨ 0 ≤ m) :
    HasDerivAt (stationaryPolynomialPrimitive Real.log a f g m n) (a*x^m*(quadratic f g x)^n) x :=
  stationaryPolynomial_deriv (fun h => Real.hasDerivAt_log h) a f g m n hx

/-- Complex algebraic weights retain regular zeros without a radical
cut. When a Laurent term needs a log, the argument is normalized at the
nonzero reference point `x`. -/
theorem stationary_polynomial_quadratic_complex (a f g x : ℂ) (m : ℤ) (n : ℕ)
    (hx : x ≠ 0 ∨ 0 ≤ m) :
    HasDerivAt (stationaryPolynomialPrimitive (fun t => Complex.log (t/x)) a f g m n)
      (a*x^m*(quadratic f g x)^n) x := by
  refine stationaryPolynomial_deriv (fun h => ?_) a f g m n hx
  simpa only [one_mul, zpow_neg_one] using constant_quadratic_reciprocal_complex 1 x x
    (by rw [div_self h]; simp)

/-- In the real homogeneous case the written positive root power is
`sqrt(g)^k * |x|^k`, also at the double zero. -/
theorem stationary_homogeneous_radical_real (a g x : ℝ) (m k : ℕ)
    (hg : 0 ≤ g) (hk : k ≠ 0) :
    HasDerivAt (fun t => a*(Real.sqrt g)^k*t^(m+1)*|t|^k/((m : ℝ)+k+1))
      (a*x^m*(Real.sqrt (quadratic 0 g x))^k) x := by
  apply (homogeneous_double_zero_real (a*(Real.sqrt g)^k) x m k hk).congr_deriv
  rw [quadratic, zero_add, Real.sqrt_mul hg, Real.sqrt_sq_eq_abs, mul_pow]
  ring

/-- The same double-zero formula in the half-integer power notation. This
is a statement about the written root's value, not a claim that the
nonzero-base `powDefined` guard holds at zero. -/
theorem stationary_homogeneous_half_power_real (a g x : ℝ) (m k : ℕ)
    (hg : 0 ≤ g) (hk : k ≠ 0) :
    HasDerivAt (fun t => a*(Real.sqrt g)^k*t^(m+1)*|t|^k/((m : ℝ)+k+1))
      (a*x^m*PowerExtension.real.pow (quadratic 0 g x) ((k : ℝ)/2)) x := by
  apply (stationary_homogeneous_radical_real a g x m k hg hk).congr_deriv
  have hq : 0 ≤ quadratic 0 g x := by unfold quadratic; positivity
  change a*x^m*(Real.sqrt (quadratic 0 g x))^k = a*x^m*(quadratic 0 g x)^((k : ℝ)/2)
  rw [show (k : ℝ)/2 = (1/2)*(k : ℝ) by ring, Real.rpow_mul_natCast hq, Real.sqrt_eq_rpow]

/-- Q0 with constant quadratic, including the released pole and regular
monomial values at the origin. -/
theorem constant_quadratic_covers_real (a b c d f p r x : ℝ) (m : ℤ)
    (hx : x ≠ 0 ∨ 0 ≤ m) :
    ∃ U, HasDerivAt U (weight PowerExtension.real f 0 r m x *
      logFactor PowerExtension.real Real.log a b c d f 0 p x) x := by
  by_cases hm : m = -1
  · subst m
    refine ⟨_, (constant_quadratic_reciprocal_real
      (PowerExtension.real.pow f r * logFactor PowerExtension.real Real.log a b c d f 0 p x)
      x (hx.resolve_right (by decide))).congr_deriv ?_⟩
    simp only [weight, quadratic, zero_mul, add_zero]
    ring
  · exact ⟨_, constant_quadratic_monomial_real a b c d f p r x m hx hm⟩

/-- The complex constant quadratic dispatch uses an anchored log only for
order `-1`. -/
theorem constant_quadratic_covers_complex (a b c d f p r x : ℂ) (m : ℤ)
    (hx : x ≠ 0 ∨ 0 ≤ m) :
    ∃ U, HasDerivAt U (weight PowerExtension.complex f 0 r m x *
      logFactor PowerExtension.complex Complex.log a b c d f 0 p x) x := by
  by_cases hm : m = -1
  · subst m
    have hx₀ := hx.resolve_right (by decide)
    refine ⟨_, (constant_quadratic_reciprocal_complex
      (PowerExtension.complex.pow f r * logFactor PowerExtension.complex Complex.log a b c d f 0 p x)
      x x (by rw [div_self hx₀]; simp)).congr_deriv ?_⟩
    simp only [weight, quadratic, zero_mul, add_zero]
    ring
  · exact ⟨_, constant_quadratic_monomial_complex a b c d f p r x m hx hm⟩

/-- Q0 on a nonzero homogeneous real source, including stationary and
varying cases at the zero divisor of the nonresonant rule. -/
theorem homogeneous_covers_real (a b c d g p r x : ℝ) (m : ℤ)
    (hQ : PowerExtension.real.powDefined (quadratic 0 g x) r)
    (hD : PowerExtension.real.powDefined (d*quadratic 0 g x) p)
    (hW : 0 < logArgument PowerExtension.real c d 0 g p x) :
    ∃ U, HasDerivAt U (weight PowerExtension.real 0 g r m x *
      logFactor PowerExtension.real Real.log a b c d 0 g p x) x := by
  have h0 := PowerDerivativeLaws.real.ne_zero _ _ hQ
  have hg : g ≠ 0 := by intro e; simp [e, quadratic] at h0
  have hx : x ≠ 0 := by intro e; simp [e, quadratic] at h0
  by_cases hn : (m : ℝ)+1+2*r = 0
  · by_cases hb : b*p = 0
    · exact ⟨_, rubi_extension_03_04_homogeneous_resonant_holds_real a b c d g p r x m hg hx hn hQ hD hW⟩
    · exact ⟨_, homogeneous_log_square_holds_real a b c d g p r x m hn hb hQ hD hW⟩
  · exact ⟨_, rubiExtension03_04Homogeneous_holds_real a b c d g p r x m hg hx hn hQ hD hW⟩

/-- Q0 on the nonzero homogeneous complex source chart. At stationary
resonance the reference point fixes the scale of the auxiliary log. -/
theorem homogeneous_covers_complex (a b c d g p r x : ℂ) (m : ℤ)
    (hQ : PowerExtension.complex.powDefined (quadratic 0 g x) r)
    (hD : PowerExtension.complex.powDefined (d*quadratic 0 g x) p)
    (hW : logArgument PowerExtension.complex c d 0 g p x ∈ Complex.slitPlane) :
    ∃ U, HasDerivAt U (weight PowerExtension.complex 0 g r m x *
      logFactor PowerExtension.complex Complex.log a b c d 0 g p x) x := by
  have h0 := PowerDerivativeLaws.complex.ne_zero _ _ hQ
  have hg : g ≠ 0 := by intro e; simp [e, quadratic] at h0
  have hx : x ≠ 0 := by intro e; simp [e, quadratic] at h0
  by_cases hn : (m : ℂ)+1+2*r = 0
  · by_cases hb : b*p = 0
    · have hσ : x⁻¹ * x ∈ Complex.slitPlane := by rw [inv_mul_cancel₀ hx]; simp
      exact ⟨_, rubi_extension_03_04_homogeneous_resonant_holds_complex a b c d g p r x⁻¹ x m hg hx hn
        hσ hQ hD hW⟩
    · exact ⟨_, homogeneous_log_square_holds_complex a b c d g p r x m hn hb hQ hD hW⟩
  · exact ⟨_, rubiExtension03_04Homogeneous_holds_complex a b c d g p r x m hg hx hn hQ hD hW⟩

/-- On the regular real radical domain a stationary log leaves only the
bare odd-half-power family. No sign conditions from the varying-log
terminals survive. -/
theorem stationary_odd_order_covers_real (a b c d f g p x : ℝ) (m k : ℤ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hQ : 0 < quadratic f g x)
    (hx : x ≠ 0 ∨ 0 ≤ m) (hb : b*p = 0) :
    ∃ U, HasDerivAt U (weight PowerExtension.real f g (oddPowerExponent ℝ k) m x *
      logFactor PowerExtension.real Real.log a b c d f g p x) x := by
  obtain ⟨h₀, hp⟩ := real_bare_half_power_bases f g x hf hg hQ
  obtain ⟨J, hJ⟩ := bare_odd_order_covers_of_bases PowerDerivativeLaws.real
    (.inl hQ) hf hg h₀ hp m k hx
  rcases mul_eq_zero.mp hb with rfl | rfl
  · exact ⟨_, zero_log_coefficient_real a c d f g p _ x m J hJ⟩
  · exact ⟨_, zero_log_exponent_real a b c d f g _ x m J hJ⟩

/-- The complex stationary logarithm uses the written constant principal
value; a constant log argument does not need a derivative chart. -/
theorem stationary_odd_order_covers_complex (a b c d f g p x : ℂ) (m k : ℤ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hQ : quadratic f g x ∈ Complex.slitPlane)
    (hx : x ≠ 0 ∨ 0 ≤ m) (hb : b*p = 0) :
    ∃ U, HasDerivAt U (weight PowerExtension.complex f g (oddPowerExponent ℂ k) m x *
      logFactor PowerExtension.complex Complex.log a b c d f g p x) x := by
  obtain ⟨J, hJ⟩ := bare_odd_order_covers_complex f g x hf hg hQ m k hx
  rcases mul_eq_zero.mp hb with rfl | rfl
  · exact ⟨_, zero_log_coefficient_complex a c d f g p _ x m J hJ⟩
  · exact ⟨_, zero_log_exponent_complex a b c d f g _ x m J hJ⟩

end OSR.RubiExtension.Logarithms
