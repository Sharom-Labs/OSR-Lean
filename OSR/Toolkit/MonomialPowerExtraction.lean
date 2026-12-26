module

public import OSR.FractionalPower.Semantics
import OSR.Toolkit.LogarithmicDerivative

@[expose] public section

/-! # Extracting a monomial from a complex power

The branch correction is locally constant and multiplies the integral of the
extracted factors; it is not part of the residual integrand.
-/

namespace OSR.Toolkit

open OSR.FractionalPower Filter Topology

/-- If `P(z) = z^r Q(z)`, the logarithmic derivative of `P^p` is the
sum of those of `(s z)^(p r)` and `(q Q)^p` on their respective charts. -/
theorem hasDerivAt_monomial_power_extraction {t r p s q D : ℂ} {Q P : ℂ → ℂ}
    (ht : PowerExtension.complex.powDefined t r)
    (hP : PowerExtension.complex.powDefined (P t) p)
    (hs : s * t ∈ Complex.slitPlane) (hq : q * Q t ∈ Complex.slitPlane)
    (hD : HasDerivAt Q D t) (hfactor : P =ᶠ[𝓝 t] fun z => z ^ r * Q z) :
    HasDerivAt (fun z => (P z) ^ p * (((s * z) ^ (p * r)) * ((q * Q z) ^ p))⁻¹) 0 t := by
  have ht0 := PowerDerivativeLaws.complex.ne_zero _ _ ht
  have hq0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hq)
  have hs0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hs)
  have hq'0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hq)
  have hS : HasLogarithmicDerivativeAsLeftFactorAt (fun z => s * z) t⁻¹ t := by
    refine ⟨mul_ne_zero hs0 ht0, ((hasDerivAt_id' t).const_mul s).congr_deriv ?_⟩
    field_simp
  have hQ : HasLogarithmicDerivativeAsLeftFactorAt Q (D * (Q t)⁻¹) t :=
    .of_hasDerivAt hq0 hD
  have hT : HasLogarithmicDerivativeAsLeftFactorAt (fun z => q * Q z) (D * (Q t)⁻¹) t := by
    refine ⟨mul_ne_zero hq'0 hq0, (hD.const_mul q).congr_deriv ?_⟩
    field_simp
  have lift {F : ℂ → ℂ} {l k : ℂ} (h : HasLogarithmicDerivativeAsLeftFactorAt F l t)
      (hk : PowerExtension.complex.powDefined (F t) k) :
      HasLogarithmicDerivativeAsLeftFactorAt (fun z => F z ^ k) (k * l) t := by
    exact h.pow PowerDerivativeLaws.complex hk (by
      change F t ^ k ≠ 0
      simp [Complex.cpow_eq_zero_iff, h.ne_zero])
  have hX := lift (.id ht0) ht
  have hN := lift ((hX.mul hQ).congr hfactor) hP
  have hDen := (lift (k := p * r) hS (.inl hs)).mul (lift (k := p) hT (.inl hq))
  exact (hN.mul hDen.inv).deriv.congr_deriv (by ring)

/-- Differencing two exponents introduces no new point restriction away from zero,
even if the source is on the negative real axis and both exponents are integers. -/
theorem complex_pow_defined_sub {z r s : ℂ}
    (hr : PowerExtension.complex.powDefined z r) (hs : PowerExtension.complex.powDefined z s) :
    PowerExtension.complex.powDefined z (s - r) := by
  rcases hr with hr | ⟨hz, m, hm⟩
  · exact .inl hr
  rcases hs with hs | ⟨_, n, hn⟩
  · exact .inl hs
  exact .inr ⟨hz, n - m, by rw [hn, hm]; push_cast; rfl⟩

/-- Exponent differencing really extracts the monomial, including for integer
exponents on the cut. -/
theorem complex_monomial_extract_at {z r s : ℂ} (hz : z ≠ 0) :
    z ^ r * z ^ (s - r) = z ^ s := by
  rw [← Complex.cpow_add _ _ hz]
  ring_nf

/-- The negative and positive charts cover every nonzero pair `z, Q(z)`. -/
theorem monomial_extraction_charts {z Q : ℂ} (hz : z ≠ 0) (hQ : Q ≠ 0) :
    ∃ s q : ℤ, (s = 1 ∨ s = -1) ∧ (q = 1 ∨ q = -1) ∧
      (s : ℂ) * z ∈ Complex.slitPlane ∧ (q : ℂ) * Q ∈ Complex.slitPlane := by
  have pick (v : ℂ) (hv : v ≠ 0) :
      ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ (k : ℂ) * v ∈ Complex.slitPlane := by
    by_cases h : v ∈ Complex.slitPlane
    · exact ⟨1, .inl rfl, by simpa using h⟩
    · refine ⟨-1, .inr rfl, ?_⟩
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
      rw [Int.cast_neg, Int.cast_one, neg_one_mul, Complex.mem_slitPlane_iff, Complex.neg_re]
      exact .inl (neg_pos.mpr (lt_of_le_of_ne h.1 fun h0 => hv (Complex.ext (by simpa using h0) (by simpa using h.2))))
  obtain ⟨s, h₁, h₂⟩ := pick z hz
  obtain ⟨q, h₃, h₄⟩ := pick Q hQ
  exact ⟨s, q, h₁, h₃, h₂, h₄⟩


section ConstantSum

private theorem cpow_euler {x k : ℂ} (hk : PowerExtension.complex.powDefined x k) :
    HasDerivAt (fun z : ℂ => z ^ k) ((k * x ^ k) * x⁻¹) x := by
  have h0 := PowerDerivativeLaws.complex.ne_zero _ _ hk
  refine (PowerDerivativeLaws.complex.deriv x k hk).congr_deriv ?_
  change k * x ^ (k - 1) = k * x ^ k * x⁻¹
  rw [Complex.cpow_sub _ _ h0, Complex.cpow_one, div_eq_mul_inv, mul_assoc]

private theorem cpow_euler_moment {t a b c d l m n C : ℂ}
    (hd : ∀ᶠ x in 𝓝 t, PowerExtension.complex.powDefined x l ∧
      PowerExtension.complex.powDefined x m ∧ PowerExtension.complex.powDefined x n)
    (he : ∀ᶠ x in 𝓝 t, a + b * x ^ l + c * x ^ m + d * x ^ n = C) :
    ∀ᶠ x in 𝓝 t, (0 : ℂ) + (b * l) * x ^ l + (c * m) * x ^ m + (d * n) * x ^ n = 0 := by
  filter_upwards [hd, eventually_eventually_nhds.2 he] with x hx hEq
  have h0 := PowerDerivativeLaws.complex.ne_zero _ _ hx.1
  have hD := ((((cpow_euler hx.1).const_mul b).const_add a).add
    ((cpow_euler hx.2.1).const_mul c)).add ((cpow_euler hx.2.2).const_mul d)
  have hZ := hD.unique ((hasDerivAt_const x C).congr_of_eventuallyEq hEq)
  apply mul_right_cancel₀ (inv_ne_zero h0)
  rw [zero_mul]
  linear_combination hZ

private theorem cpow_euler_zeros {t a b c d l m n C : ℂ}
    (hd : ∀ᶠ x in 𝓝 t, PowerExtension.complex.powDefined x l ∧
      PowerExtension.complex.powDefined x m ∧ PowerExtension.complex.powDefined x n)
    (he : ∀ᶠ x in 𝓝 t, a + b * x ^ l + c * x ^ m + d * x ^ n = C) :
    l * b * (l - m) * (l - n) = 0 ∧ m * c * (m - l) * (m - n) = 0 ∧ n * d * (n - l) * (n - m) = 0 := by
  have h₁ := cpow_euler_moment hd he
  have h₂ := cpow_euler_moment hd h₁
  have h₃ := cpow_euler_moment hd h₂
  have ht := PowerDerivativeLaws.complex.ne_zero _ _ hd.self_of_nhds.1
  have hn (k : ℂ) : t ^ k ≠ 0 := by simp [Complex.cpow_eq_zero_iff, ht]
  have H₁ := h₁.self_of_nhds
  have H₂ := h₂.self_of_nhds
  have H₃ := h₃.self_of_nhds
  exact ⟨(mul_eq_zero.mp (show l * b * (l - m) * (l - n) * t ^ l = 0 by
      linear_combination H₃ - (m + n) * H₂ + (m * n) * H₁)).resolve_right (hn l),
    (mul_eq_zero.mp (show m * c * (m - l) * (m - n) * t ^ m = 0 by
      linear_combination H₃ - (l + n) * H₂ + (l * n) * H₁)).resolve_right (hn m),
    (mul_eq_zero.mp (show n * d * (n - l) * (n - m) * t ^ n = 0 by
      linear_combination H₃ - (l + m) * H₂ + (l * m) * H₁)).resolve_right (hn n)⟩

/-- If a sum of three nonzero powers is locally constant, all exponents agree and
all coefficients cancel. An exponent occurring once could not vanish in the
Euler derivative; with at most three terms there is no room for two groups. -/
theorem constant_cpow_sum_three {t a b c d l m n C : ℂ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hD : d ≠ 0) (hl : l ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0)
    (hd : ∀ᶠ x in 𝓝 t, PowerExtension.complex.powDefined x l ∧
      PowerExtension.complex.powDefined x m ∧ PowerExtension.complex.powDefined x n)
    (he : ∀ᶠ x in 𝓝 t, a + b * x ^ l + c * x ^ m + d * x ^ n = C) :
    l = m ∧ l = n ∧ b + c + d = 0 := by
  obtain ⟨el, em, en⟩ := cpow_euler_zeros hd he
  have e₁ : l = m ∨ l = n := by simpa [mul_eq_zero, hl, hb, sub_eq_zero] using el
  have e₂ : m = l ∨ m = n := by simpa [mul_eq_zero, hm, hc, sub_eq_zero] using em
  have e₃ : n = l ∨ n = m := by simpa [mul_eq_zero, hn, hD, sub_eq_zero] using en
  have e : l = m ∧ l = n := by
    rcases e₁ with rfl | rfl
    · exact ⟨rfl, (e₃.elim id id).symm⟩
    · exact ⟨(e₂.elim id id).symm, rfl⟩
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨rfl, rfl, ?_⟩
  have h := (cpow_euler_moment hd he).self_of_nhds
  have ht := PowerDerivativeLaws.complex.ne_zero _ _ hd.self_of_nhds.1
  have hz : t ^ l ≠ 0 := by simp [Complex.cpow_eq_zero_iff, ht]
  exact (mul_eq_zero.mp (show (b + c + d) * (l * t ^ l) = 0 by linear_combination h)).resolve_right (mul_ne_zero hl hz)

/-- Two nonzero powers can only sum to a constant by equal-exponent cancellation. -/
theorem constant_cpow_sum_two {t a b c l m C : ℂ}
    (hb : b ≠ 0) (hl : l ≠ 0) (hm : m ≠ 0)
    (hd : ∀ᶠ x in 𝓝 t, PowerExtension.complex.powDefined x l ∧ PowerExtension.complex.powDefined x m)
    (he : ∀ᶠ x in 𝓝 t, a + b * x ^ l + c * x ^ m = C) :
    l = m ∧ b + c = 0 := by
  have hd' : ∀ᶠ x in 𝓝 t, PowerExtension.complex.powDefined x l ∧
      PowerExtension.complex.powDefined x m ∧ PowerExtension.complex.powDefined x m :=
    hd.mono fun _ hx => ⟨hx.1, hx.2, hx.2⟩
  have he' : ∀ᶠ x in 𝓝 t, a + b * x ^ l + c * x ^ m + 0 * x ^ m = C := by simpa using he
  obtain ⟨el, _, _⟩ := cpow_euler_zeros hd' he'
  have el' : l = m := by simpa [mul_eq_zero, hl, hb, sub_eq_zero] using el
  subst m
  refine ⟨rfl, ?_⟩
  have h := (cpow_euler_moment hd' he').self_of_nhds
  have ht := PowerDerivativeLaws.complex.ne_zero _ _ hd.self_of_nhds.1
  have hz : t ^ l ≠ 0 := by simp [Complex.cpow_eq_zero_iff, ht]
  exact (mul_eq_zero.mp (show (b + c) * (l * t ^ l) = 0 by linear_combination h)).resolve_right (mul_ne_zero hl hz)

end ConstantSum

end OSR.Toolkit
