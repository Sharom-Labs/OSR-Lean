module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
public import OSR.RubiExtension.Chapter03.Section03_04.WorkOrderCoverage
import OSR.RubiExtension.Chapter03.Section03_04.IntegerOrderCoverage
import OSR.RubiExtension.Chapter03.Section03_04.RealWorkPrimitiveCoverage
import OSR.RubiExtension.Chapter03.Section03_04.StationaryQuadraticCoverage

@[expose] public noncomputable section

/-! # Local coverage for aligned log weights

Split the twice-quadratic order by parity before imposing any cut on the
quadratic itself. In particular a negative real value of the quadratic
is not excluded when its exponent is integral. -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

private theorem half_even (K : Type) [Field K] [CharZero K] (n : ℤ) (h : n % 2 = 0) :
    (n : K)/2 = ((n/2 : ℤ) : K) := by
  have he : n = 2*(n/2) := by omega
  have hc : (n : K) = 2*((n/2 : ℤ) : K) := by exact_mod_cast he
  rw [hc]
  ring

private theorem half_odd (K : Type) [Field K] [CharZero K] (n : ℤ) (h : n % 2 ≠ 0) :
    (n : K)/2 = oddPowerExponent K ((n+1)/2) := by
  have he : n = 2*((n+1)/2)-1 := by omega
  have hc : (n : K) = 2*(((n+1)/2 : ℤ) : K)-1 := by exact_mod_cast he
  unfold oddPowerExponent
  conv_lhs => rw [hc]
  ring

/-- The aligned complex lattice is covered on every regular nonzero-base
source chart. Auxiliary results need no additional chart hypothesis.
Constant coefficients use the separate constant-quadratic dispatch. -/
theorem aligned_nonzero_quadratic_covers_complex (a b c d f g p x : ℂ) (m n : ℤ)
    (hx : x ≠ 0 ∨ 0 ≤ m) (hnz : quadratic f g x ≠ 0)
    (hs : n % 2 ≠ 0 → quadratic f g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane) :
    ∃ U, HasDerivAt U (weight PowerExtension.complex f g ((n : ℂ)/2) m x *
      logFactor PowerExtension.complex Complex.log a b c d f g p x) x := by
  by_cases hg : g = 0
  · subst g
    exact constant_quadratic_covers_complex a b c d f p _ x m hx
  by_cases hf : f = 0
  · subst f
    apply homogeneous_covers_complex a b c d g p _ x m _ hD hW
    by_cases h : n % 2 = 0
    · rw [half_even ℂ n h]
      exact PowerDerivativeLaws.complex.int_defined _ _ hnz
    · exact .inl (hs h)
  by_cases h : n % 2 = 0
  · rw [half_even ℂ n h]
    exact integer_order_covers_complex a b c d f g p x hf hg hnz hD hW m (n/2) hx
  · rw [half_odd ℂ n h]
    exact odd_order_covers_complex a b c d f g p x hf hg (hs h) hD hW m ((n+1)/2) hx

/-- Real coverage assembled from the available real terminals. The last
three hypotheses state precisely where this assembly uses those terminals
rather than a complex primitive or a new real head. -/
theorem aligned_nonzero_quadratic_covers_real (a b c d f g p x : ℝ) (m n : ℤ)
    (hx : x ≠ 0 ∨ 0 ≤ m) (hnz : quadratic f g x ≠ 0)
    (hs : n % 2 ≠ 0 → 0 < quadratic f g x)
    (hD : PowerExtension.real.powDefined (d*quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x)
    (hRat : f ≠ 0 → g ≠ 0 → n % 2 = 0 → m % 2 = 0 → n/2 < 0 → 0 < -f/g ∨ b*p = 0)
    (hEven : f ≠ 0 → g ≠ 0 → n % 2 ≠ 0 → b*p ≠ 0 → ¬ (n = -1 ∧ m < 0 ∧ m % 2 = 0) → workOrderBase m = 0 → 0 < g)
    (hPole : f ≠ 0 → g ≠ 0 → n % 2 ≠ 0 → b*p ≠ 0 → workOrderBase m = -1 → 0 < f) :
    ∃ U, HasDerivAt U (weight PowerExtension.real f g ((n : ℝ)/2) m x *
      logFactor PowerExtension.real Real.log a b c d f g p x) x := by
  by_cases hg : g = 0
  · subst g
    exact constant_quadratic_covers_real a b c d f p _ x m hx
  by_cases hf : f = 0
  · subst f
    apply homogeneous_covers_real a b c d g p _ x m _ hD hW
    by_cases h : n % 2 = 0
    · rw [half_even ℝ n h]
      exact PowerDerivativeLaws.real.int_defined _ _ hnz
    · exact .inl (hs h)
  by_cases h : n % 2 = 0
  · rw [half_even ℝ n h]
    exact integer_order_covers_real a b c d f g p x hf hg hnz hD hW m (n/2) hx (hRat hf hg h)
  · by_cases ht : n = -1 ∧ m < 0 ∧ m % 2 = 0
    · obtain ⟨rfl, hm, he⟩ := ht
      simpa only [Int.cast_neg, Int.cast_one] using negative_even_half_log_weight_covers_real
        a b c d f g p x m hf hg (hx.resolve_right (not_le.mpr hm)) (hs h) hD hW hm he
    · rw [half_odd ℝ n h]
      by_cases hb : b*p = 0
      · exact stationary_odd_order_covers_real a b c d f g p x m ((n+1)/2) hf hg (hs h) hx hb
      · exact odd_order_covers_real a b c d f g p x hf hg (hs h) hD hW m ((n+1)/2) hx
          (hEven hf hg h hb ht) (hPole hf hg h hb)

/-- At zero log slope use the complex bare continuation. In particular
an argument like `c = -1` of the resulting constant log is not tested
against the slit of a varying logarithm. -/
theorem aligned_stationary_nonzero_quadratic_covers_complex (a b c d f g p x : ℂ) (m n : ℤ)
    (hx : x ≠ 0 ∨ 0 ≤ m) (hnz : quadratic f g x ≠ 0)
    (hs : n % 2 ≠ 0 → quadratic f g x ∈ Complex.slitPlane) (hb : b*p = 0) :
    ∃ U, HasDerivAt U (weight PowerExtension.complex f g ((n : ℂ)/2) m x *
      logFactor PowerExtension.complex Complex.log a b c d f g p x) x := by
  have hd : PowerExtension.complex.powDefined (1*quadratic f g x) 0 := by
    simpa using PowerDerivativeLaws.complex.int_defined _ 0 hnz
  have hw : logArgument PowerExtension.complex 1 1 f g 0 x ∈ Complex.slitPlane := by
    simp [logArgument, PowerExtension.complex]
  obtain ⟨J, h⟩ := aligned_nonzero_quadratic_covers_complex 1 0 1 1 f g 0 x m n hx hnz hs hd hw
  have hJ : HasDerivAt J (weight PowerExtension.complex f g ((n : ℂ)/2) m x) x := by
    simpa only [logFactor, zero_mul, add_zero, mul_one] using h
  rcases mul_eq_zero.mp hb with rfl | rfl
  · exact ⟨_, zero_log_coefficient_complex a c d f g p _ x m J hJ⟩
  · exact ⟨_, zero_log_exponent_complex a b c d f g _ x m J hJ⟩

/-- Complex coverage with the two written quadratic patterns instead of
an already normalized inner base. Proportionality is used without
factoring or splitting either principal head. -/
theorem aligned_pattern_covers_complex (a b c u v f g p x : ℂ) (m n : ℤ)
    (halign : u*g-v*f = 0) (hx : x ≠ 0 ∨ 0 ≤ m) (hQ : quadratic f g x ≠ 0)
    (hs : n % 2 ≠ 0 → quadratic f g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (quadratic u v x) p)
    (hW : c * PowerExtension.complex.pow (quadratic u v x) p ∈ Complex.slitPlane) :
    ∃ U, HasDerivAt U (weight PowerExtension.complex f g ((n : ℂ)/2) m x *
      (a+b*Complex.log (c * PowerExtension.complex.pow (quadratic u v x) p))) x := by
  have hfg : f ≠ 0 ∨ g ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (by simp [quadratic, h.1, h.2])
  obtain ⟨d, hd⟩ := aligned_binomials halign hfg
  have he : quadratic u v x = d*quadratic f g x := hd x
  rw [he] at hD hW ⊢
  exact aligned_nonzero_quadratic_covers_complex a b c d f g p x m n hx hQ hs hD hW

/-- Real coverage from the coefficient test in the written pattern,
with the available real terminal guards unchanged. -/
theorem aligned_pattern_covers_real (a b c u v f g p x : ℝ) (m n : ℤ)
    (halign : u*g-v*f = 0) (hx : x ≠ 0 ∨ 0 ≤ m) (hQ : quadratic f g x ≠ 0)
    (hs : n % 2 ≠ 0 → 0 < quadratic f g x)
    (hD : PowerExtension.real.powDefined (quadratic u v x) p)
    (hW : 0 < c * PowerExtension.real.pow (quadratic u v x) p)
    (hRat : f ≠ 0 → g ≠ 0 → n % 2 = 0 → m % 2 = 0 → n/2 < 0 → 0 < -f/g ∨ b*p = 0)
    (hEven : f ≠ 0 → g ≠ 0 → n % 2 ≠ 0 → b*p ≠ 0 → ¬ (n = -1 ∧ m < 0 ∧ m % 2 = 0) → workOrderBase m = 0 → 0 < g)
    (hPole : f ≠ 0 → g ≠ 0 → n % 2 ≠ 0 → b*p ≠ 0 → workOrderBase m = -1 → 0 < f) :
    ∃ U, HasDerivAt U (weight PowerExtension.real f g ((n : ℝ)/2) m x *
      (a+b*Real.log (c * PowerExtension.real.pow (quadratic u v x) p))) x := by
  have hfg : f ≠ 0 ∨ g ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ (by simp [quadratic, h.1, h.2])
  obtain ⟨d, hd⟩ := aligned_binomials halign hfg
  have he : quadratic u v x = d*quadratic f g x := hd x
  rw [he] at hD hW ⊢
  exact aligned_nonzero_quadratic_covers_real a b c d f g p x m n hx hQ hs hD hW hRat hEven hPole

/-- With an erased or stationary log all real bare continuations are
available, even at coefficient signs for which the corresponding
varying real logarithm is not covered. -/
theorem aligned_stationary_nonzero_quadratic_covers_real (a b c d f g p x : ℝ) (m n : ℤ)
    (hx : x ≠ 0 ∨ 0 ≤ m) (hnz : quadratic f g x ≠ 0)
    (hs : n % 2 ≠ 0 → 0 < quadratic f g x) (hb : b*p = 0) :
    ∃ U, HasDerivAt U (weight PowerExtension.real f g ((n : ℝ)/2) m x *
      logFactor PowerExtension.real Real.log a b c d f g p x) x := by
  have hd : PowerExtension.real.powDefined (1*quadratic f g x) 0 := by
    simpa using PowerDerivativeLaws.real.int_defined _ 0 hnz
  have hw : 0 < logArgument PowerExtension.real 1 1 f g 0 x := by
    simp [logArgument, PowerExtension.real]
  obtain ⟨J, h⟩ := aligned_nonzero_quadratic_covers_real 1 0 1 1 f g 0 x m n hx hnz hs hd hw
    (by simp) (by simp) (by simp)
  have hJ : HasDerivAt J (weight PowerExtension.real f g ((n : ℝ)/2) m x) x := by
    simpa only [logFactor, zero_mul, add_zero, mul_one] using h
  rcases mul_eq_zero.mp hb with rfl | rfl
  · exact ⟨_, zero_log_coefficient_real a c d f g p _ x m J hJ⟩
  · exact ⟨_, zero_log_exponent_real a b c d f g _ x m J hJ⟩

/-- For a closed nonnegative integer power the stationary real formula
also covers quadratic zeros. The exponent is interpreted algebraically
there, not through the nonzero-base guard for symbolic powers. -/
theorem aligned_stationary_polynomial_covers_real (a b c d f g p x : ℝ) (m : ℤ) (k : ℕ)
    (hx : x ≠ 0 ∨ 0 ≤ m) (hb : b*p = 0) :
    ∃ U, HasDerivAt U (weight PowerExtension.real f g (k : ℝ) m x *
      logFactor PowerExtension.real Real.log a b c d f g p x) x := by
  have dJ := stationary_polynomial_quadratic_real 1 f g x m k hx
  have hJ : HasDerivAt (stationaryPolynomialPrimitive Real.log 1 f g m k)
      (weight PowerExtension.real f g (k : ℝ) m x) x := by
    simpa only [weight, PowerExtension.real, Real.rpow_natCast, one_mul] using dJ
  rcases mul_eq_zero.mp hb with rfl | rfl
  · exact ⟨_, zero_log_coefficient_real a c d f g p _ x m _ hJ⟩
  · exact ⟨_, zero_log_exponent_real a b c d f g _ x m _ hJ⟩

/-- The complex polynomial continuation similarly needs no radical or
quadratic nonzero guard. -/
theorem aligned_stationary_polynomial_covers_complex (a b c d f g p x : ℂ) (m : ℤ) (k : ℕ)
    (hx : x ≠ 0 ∨ 0 ≤ m) (hb : b*p = 0) :
    ∃ U, HasDerivAt U (weight PowerExtension.complex f g (k : ℂ) m x *
      logFactor PowerExtension.complex Complex.log a b c d f g p x) x := by
  have dJ := stationary_polynomial_quadratic_complex 1 f g x m k hx
  have hJ : HasDerivAt (stationaryPolynomialPrimitive (fun t => Complex.log (t / x)) 1 f g m k)
      (weight PowerExtension.complex f g (k : ℂ) m x) x := by
    simpa only [weight, PowerExtension.complex, Complex.cpow_natCast, one_mul] using dJ
  rcases mul_eq_zero.mp hb with rfl | rfl
  · exact ⟨_, zero_log_coefficient_complex a c d f g p _ x m _ hJ⟩
  · exact ⟨_, zero_log_exponent_complex a b c d f g _ x m _ hJ⟩

end OSR.RubiExtension.Logarithms
