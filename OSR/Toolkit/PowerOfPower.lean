module

public import OSR.HeadSemantics
import OSR.Toolkit.PowersOfXOutOfSums
import OSR.Toolkit.QuotientOfRoots

/-!
# When `(x^k)^s = x^(k s)`

A substitution `y = x^k` needs this for the exponents `s` of the new integrand. For an integer `s` it always holds. For any other `s`:

* `IsPowerOfPowerAt`: both powers have a value at the point, and they are equal;
* `isPowerOfPowerAt_real`: over ℝ for `x > 0`;
* `isPowerOfPowerAt_real_of_small_exponent`: over ℝ for every `x` where `x^k` and `x^(k s)` have a value, if `-1 ≤ k ≤ 1` and `k ≠ 0`;
* `isPowerOfPowerAt_complex`: over ℂ off the negative real axis for a real `k` from -1 to 1.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `(v^k)^s` and `v^(k s)` have a value, and they are equal. -/
structure IsPowerOfPowerAt (P : PowerExtension I) (k s v : 𝕜) : Prop where
  base : P.powDefined v (k * s)
  defined : P.powDefined (P.pow v k) s
  eq : P.pow (P.pow v k) s = P.pow v (k * s)

/-- Over ℝ this holds for `v > 0`. -/
theorem isPowerOfPowerAt_real {E : HeadInterpretation ℝ} {k s v : ℝ} (hv : 0 < v) : IsPowerOfPowerAt (PowerExtension.realWithHeads E) k s v :=
  ⟨.inl hv, .inl (Real.rpow_pos_of_pos hv k), (Real.rpow_mul hv.le k s).symm⟩

/-- Over ℝ it also holds for every `v` for which `v^(k s)` and `v^k` have a value, if `k ≠ 0` is from -1 to 1: for `v < 0`, `k = ±1` and `s` is an integer. -/
theorem isPowerOfPowerAt_real_of_small_exponent {E : HeadInterpretation ℝ} {k s v : ℝ} (k0 : k ≠ 0) (h1 : -1 ≤ k) (h2 : k ≤ 1)
    (hk : (PowerExtension.realWithHeads E).powDefined v k) (hs : (PowerExtension.realWithHeads E).powDefined v (k * s)) : IsPowerOfPowerAt (PowerExtension.realWithHeads E) k s v := by
  rcases hk with hv | ⟨v0, j, rfl⟩
  · exact isPowerOfPowerAt_real hv
  have hs0 := hs
  rcases hs with hv | ⟨-, i, hi⟩
  · exact isPowerOfPowerAt_real hv
  have k1 : -1 ≤ j := by exact_mod_cast h1
  have k2 : j ≤ 1 := by exact_mod_cast h2
  have k0 : j ≠ 0 := by exact_mod_cast k0
  have hj : j = -1 ∨ j = 1 := by omega
  have hs : s = ((j * i : ℤ) : ℝ) := by rcases hj with rfl | rfl <;> push_cast at hi ⊢ <;> linarith
  have hb : (PowerExtension.realWithHeads E).powDefined v ((j : ℝ) * ((j * i : ℤ) : ℝ)) := hs ▸ hs0
  rw [hs]
  have hz : v ^ (j : ℝ) ≠ 0 := by rw [Real.rpow_intCast]; exact zpow_ne_zero j v0
  refine ⟨hb, .inr ⟨hz, _, rfl⟩, ?_⟩
  change (v ^ (j : ℝ)) ^ ((j * i : ℤ) : ℝ) = v ^ ((j : ℝ) * ((j * i : ℤ) : ℝ))
  rw [show (j : ℝ) * ((j * i : ℤ) : ℝ) = ((j * (j * i) : ℤ) : ℝ) by push_cast; ring]
  simp only [Real.rpow_intCast, zpow_mul]

/-- Over ℂ it holds for `v` off the cut and a real `k` from -1 to 1. -/
theorem isPowerOfPowerAt_complex {E : HeadInterpretation ℂ} {k s v : ℂ} {κ : ℝ} (hk : k = κ) (h1 : -1 ≤ κ) (h2 : κ ≤ 1) (hv : v ∈ Complex.slitPlane) :
    IsPowerOfPowerAt (PowerExtension.complexWithHeads E) k s v := by
  subst hk
  have v0 := Complex.slitPlane_ne_zero hv
  obtain ⟨hz, hzarg⟩ := arg_cpow_ofReal hv h1 h2
  refine ⟨.inl hv, .inl hz, ?_⟩
  have hi : (Complex.log v * (κ : ℂ)).im = (v ^ (κ : ℂ)).arg := by rw [Complex.im_mul_ofReal, Complex.log_im, hzarg]; ring
  have hlog : Complex.log (v ^ (κ : ℂ)) = Complex.log v * κ := by
    rw [Complex.cpow_def_of_ne_zero v0, Complex.log_exp (by rw [hi]; exact Complex.neg_pi_lt_arg _) (by rw [hi]; exact Complex.arg_le_pi _)]
  change (v ^ (κ : ℂ)) ^ s = v ^ ((κ : ℂ) * s)
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz), hlog, Complex.cpow_def_of_ne_zero v0, mul_assoc]

/-- The same with the conditions on `k` in the form in which a rule states them over ℂ. -/
theorem isPowerOfPowerAt_complex_of_conditions {E : HeadInterpretation ℂ} {k s v : ℂ} (hv : v ∈ Complex.slitPlane)
    (h1 : (FieldInterpretation.complex.withHeadInterpretation E).lt (-1) k ∨ k = -1) (h2 : (FieldInterpretation.complex.withHeadInterpretation E).lt k 1 ∨ 1 = k) :
    IsPowerOfPowerAt (PowerExtension.complexWithHeads E) k s v := by
  obtain ⟨κ, hk, h3, h4⟩ := exists_real_of_mem_Icc h1 h2
  exact isPowerOfPowerAt_complex hk h3 h4 hv

/-- Over ℝ, `v^(n ((m + 1)/n - 1)) = v^(m + 1 - n)` has a value where `v^m` and `v^n` have one. -/
theorem powDefined_mul_ratio_sub_one_real {E : HeadInterpretation ℝ} {m n v : ℝ} (n0 : n ≠ 0) (hm : (PowerExtension.realWithHeads E).powDefined v m)
    (hn : (PowerExtension.realWithHeads E).powDefined v n) : (PowerExtension.realWithHeads E).powDefined v (n * ((m + 1) * n⁻¹ + -1 * 1)) := by
  have e : n * ((m + 1) * n⁻¹ + -1 * 1) = m + 1 - n := by field_simp; ring
  rw [e]
  rcases hm with h | ⟨h0, j, rfl⟩
  · exact .inl h
  rcases hn with h | ⟨-, i, rfl⟩
  · exact .inl h
  exact .inr ⟨h0, j + 1 - i, by push_cast; ring⟩

end OSR.Toolkit
