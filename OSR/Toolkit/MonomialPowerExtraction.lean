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

end OSR.Toolkit
