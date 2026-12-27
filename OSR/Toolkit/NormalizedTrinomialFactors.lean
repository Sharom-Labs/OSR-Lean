module

public import OSR.FractionalPower.Functions
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.IntegerValues

@[expose] public section

/-! # Principal powers of normalized trinomial factors

The base factors algebraically even when the discriminant root is on its cut. The quotient
of their powers is handled by logarithmic slopes, without splitting a noninteger power.
-/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem cpow_derivative_by_logSlope {f : ℂ → ℂ} {df t e : ℂ} (hf : HasDerivAt f df t)
    (he : PowerExtension.complex.powDefined (f t) e) :
    HasDerivAt (fun v => f v ^ e) (f t ^ e * (e * (df / f t))) t := by
  have L := PowerDerivativeLaws.complex
  have hn := L.ne_zero _ _ he
  refine ((L.deriv _ _ he).comp t hf).congr_deriv ?_
  change e * f t ^ (e - 1) * df = _
  rw [Complex.cpow_sub _ _ hn, Complex.cpow_one]
  ring

/-- A constant multiple of a product and the product have the same logarithmic slope. -/
theorem normalized_trinomial_weight_hasDerivAt_zero {Q A B : ℂ → ℂ} {a p t q' a' b' : ℂ} (j : ℤ)
    (hQ : HasDerivAt Q q' t) (hA : HasDerivAt A a' t) (hB : HasDerivAt B b' t)
    (hEq : ∀ᶠ v in 𝓝 t, Q v = a * A v * B v)
    (dQ : PowerExtension.complex.powDefined (Q t) (p - j)) (dA : PowerExtension.complex.powDefined (A t) (p - j))
    (dB : PowerExtension.complex.powDefined (B t) (p - j)) :
    HasDerivAt (fun v => a ^ j * Q v ^ (p - j) * ((A v ^ (p - j) * B v ^ (p - j))⁻¹)) 0 t := by
  have L := PowerDerivativeLaws.complex
  have q0 := L.ne_zero _ _ dQ
  have a0 := L.ne_zero _ _ dA
  have b0 := L.ne_zero _ _ dB
  have aq0 : A t ^ (p - j) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl a0)
  have bq0 : B t ^ (p - j) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl b0)
  have de := (((hA.const_mul a).fun_mul hB).congr_of_eventuallyEq hEq).unique hQ
  have eq : q' / Q t = a' / A t + b' / B t := by
    simpa only [div_eq_mul_inv] using logDeriv_of_eq_const_mul_product q0 a0 b0 (hEq.self_of_nhds) (by rw [← de]; ring)
  have d1 := cpow_derivative_by_logSlope hQ dQ
  have d2 := cpow_derivative_by_logSlope hA dA
  have d3 := cpow_derivative_by_logSlope hB dB
  refine ((d1.const_mul (a ^ j)).fun_mul ((d2.fun_mul d3).inv (mul_ne_zero aq0 bq0))).congr_deriv ?_
  simp only [eq, Pi.mul_apply, Pi.inv_apply]
  generalize A t ^ (p - ↑j) = X at *
  generalize B t ^ (p - ↑j) = Y at *
  field_simp
  ring

/-- The integer shift in the printed quotient cancels using the factored base, not a splitting of a complex power. -/
theorem normalized_trinomial_weight_mul {a Q A B p : ℂ} (j : ℤ)
    (h : Q = a * A * B) (hQ : Q ≠ 0) :
    a ^ j * Q ^ (p - j) * ((A ^ (p - j) * B ^ (p - j))⁻¹) * (A ^ p * B ^ p) = Q ^ p := by
  have hAB : a * A * B ≠ 0 := h ▸ hQ
  have hA := right_ne_zero_of_mul (left_ne_zero_of_mul hAB)
  have hB := right_ne_zero_of_mul hAB
  have h1 : A ^ p ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hA)
  have h2 : B ^ p ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hB)
  rw [Complex.cpow_sub _ _ hQ, Complex.cpow_sub _ _ hA, Complex.cpow_sub _ _ hB,
    Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_intCast]
  have h3 : Q ^ j = a ^ j * A ^ j * B ^ j := by rw [h, mul_zpow, mul_zpow]
  field_simp [zpow_ne_zero j hA, zpow_ne_zero j hB]
  rw [h3]
  ring

/-- Both normalized factors leave their cuts together in arbitrarily small neighborhoods. -/
theorem frequently_normalized_trinomial_factors_off_cuts {t n u v : ℂ} (hn : n ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : ∀ᶠ w in 𝓝 t, PowerExtension.complex.powDefined w n) :
    ∃ᶠ w in 𝓝 t, ∀ᶠ z in 𝓝 w, 1 + u * z ^ n ∈ Complex.slitPlane ∧ 1 + v * z ^ n ∈ Complex.slitPlane := by
  have L := PowerDerivativeLaws.complex
  have H {w c : ℂ} (hw : PowerExtension.complex.powDefined w n) (hc : c ≠ 0) :
      ∃ d ≠ 0, HasDerivAt (fun z => 1 + c * z ^ n) d w := by
    have hn' : (w ^ (n - 1)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (L.ne_zero _ _ hw))
    exact ⟨_, mul_ne_zero hc (mul_ne_zero hn hn'), ((L.deriv _ _ hw).const_mul c).const_add 1⟩
  have hN {w c : ℂ} (hw : PowerExtension.complex.powDefined w n) (h : 1 + c * w ^ n ∈ Complex.slitPlane) :
      ∀ᶠ z in 𝓝 w, 1 + c * z ^ n ∈ Complex.slitPlane :=
    (((L.deriv _ _ hw).const_mul c).const_add 1).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds h)
  obtain ⟨d, hd, hdu⟩ := H hx.self_of_nhds hu
  refine frequently_frequently_nhds.1 (((frequently_mem_slitPlane_of_hasDerivAt hdu hd).and_eventually hx.eventually_nhds).mono
    fun w hw => ?_)
  obtain ⟨e, he, hev⟩ := H hw.2.self_of_nhds hv
  exact ((frequently_mem_slitPlane_of_hasDerivAt hev he).and_eventually ((hN hw.2.self_of_nhds hw.1).and hw.2)).mono
    fun z hz => (hN hz.2.2 hz.2.1).and (hN hz.2.2 hz.1)

theorem normalized_trinomial_factorization {a b c s : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hs : s ^ 2 = b ^ 2 + -1 * 4 * a * c) (z : ℂ) :
    (b + s) ≠ 0 ∧ (b + -s) ≠ 0 ∧
      a + b * z + c * z ^ 2 = a * (1 + 2 * c * z * (b + s)⁻¹) * (1 + 2 * c * z * (b + -s)⁻¹) := by
  have hP : (b + s) * (b + -s) = 4 * a * c := by linear_combination -hs
  have hn : (b + s) * (b + -s) ≠ 0 := hP ▸ mul_ne_zero (mul_ne_zero (by norm_num) ha) hc
  have hp := left_ne_zero_of_mul hn
  have hm := right_ne_zero_of_mul hn
  refine ⟨hp, hm, ?_⟩
  field_simp
  linear_combination (b * z + c * z ^ 2) * hP

theorem inverse_two_ne_int (j : ℤ) : (2 : ℂ)⁻¹ ≠ j := by
  intro h
  have he : (1 : ℂ) = (j : ℂ) * 2 := (div_eq_iff (by norm_num)).1 (by simpa only [one_div] using h)
  have hj : (1 : ℤ) = j * 2 := by exact_mod_cast he
  omega

theorem inverse_two_toInt_empty (j : ℤ) : FieldInterpretation.complex.toInt? (2 : ℂ)⁻¹ ≠ some j :=
  fun h => inverse_two_ne_int j ((intValue?_eq_some_iff _ _).1 h)

theorem cpowDefined_add_neg_int {e z : ℂ} (h : PowerExtension.complex.powDefined z e) (j : ℤ) :
    PowerExtension.complex.powDefined z (e + -(j : ℂ)) := by
  rcases h with h | ⟨h, k, rfl⟩
  · exact .inl h
  · exact .inr ⟨h, k - j, by push_cast; ring⟩

end OSR.Toolkit
