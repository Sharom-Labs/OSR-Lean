module

public import OSR.Heads.GCD
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.LocalSubstitution

@[expose] public section

/-!
# Powers of x as new variables, with symbolic exponents

* `InterpretationLaws.pow_eq_mul_sq_pow_of_odd`, `pow_eq_mul_sq_pow_real`: x^m = x (x^2)^((m - 1)/2), for odd m, and over ℝ for every m that is no even integer;
* `InterpretationLaws.scaled_pow_add_of_integer_exponent`, `scaled_pow_add_real_of_pos`: (e x)^(q + s) = (e x)^q e^s x^s;
* `exists_gcd_factorization_of_integers`: the head `arith1#gcd` of m + 1 and n;
* `InterpretationLaws.zpow_pow_div_eq_pow`, `InterpretationLaws.pow_eq_pow_zpow_mul_zpow_mul_inv`: powers of x as powers of x^k;
* `exists_scaled_pow_eq_mul_sq_pow_real`, `exists_scaled_pow_eq_mul_sq_pow_complex`: (e x)^m/(x (x^2)^((m + 1)/2 - 1)) is constant near each point.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `x ^ m = x (x²) ^ ((m - 1)/2)` for an odd integer `m`. -/
theorem InterpretationLaws.pow_eq_mul_sq_pow_of_odd {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {v m : 𝕜}
    (hm : ∃ k : ℤ, (m + -1 * 1) * 2⁻¹ = k) (h : P.powDefined v m) :
    v ≠ 0 ∧ P.powDefined (v ^ 2) ((m + -1 * 1) * 2⁻¹) ∧ P.pow v m = v * P.pow (v ^ 2) ((m + -1 * 1) * 2⁻¹) := by
  obtain ⟨k, hk⟩ := hm
  have v0 := L.pow.ne_zero _ _ h
  have e : m = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk
  refine ⟨v0, by rw [hk]; exact L.pow.int_defined _ _ (pow_ne_zero 2 v0), ?_⟩
  rw [hk, e, L.pow.pow_int, L.pow.pow_int, zpow_add₀ v0, zpow_one, zpow_mul, mul_comm]
  norm_cast

/-- `x ^ m = x (x²) ^ ((m - 1)/2)` over ℝ, unless `m` is an even integer. -/
theorem pow_eq_mul_sq_pow_real (E : HeadInterpretation ℝ) {v m : ℝ} (hm : ¬ ∃ k : ℤ, m * 2⁻¹ = k) (h : (PowerExtension.realWithHeads E).powDefined v m) :
    v ≠ 0 ∧ (PowerExtension.realWithHeads E).powDefined (v ^ 2) ((m + -1 * 1) * 2⁻¹) ∧
      (PowerExtension.realWithHeads E).pow v m = v * (PowerExtension.realWithHeads E).pow (v ^ 2) ((m + -1 * 1) * 2⁻¹) := by
  by_cases ho : ∃ k : ℤ, (m + -1 * 1) * 2⁻¹ = k
  · exact (InterpretationLaws.realWithHeads E).pow_eq_mul_sq_pow_of_odd ho h
  have v0 := (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ h
  refine ⟨v0, .inl (by positivity), ?_⟩
  have hp : 0 < v := by
    rcases h with h | ⟨-, k, hk⟩
    · exact h
    · exfalso
      rcases Int.even_or_odd' k with ⟨j, hj | hj⟩
      · exact hm ⟨j, by rw [hk, hj]; push_cast; ring⟩
      · exact ho ⟨j, by rw [hk, hj]; push_cast; ring⟩
  change v ^ m = v * (v ^ 2) ^ ((m + -1 * 1) * 2⁻¹)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  nth_rw 2 [← Real.rpow_one v]
  rw [← Real.rpow_add hp]
  congr 1
  push_cast
  ring

/-- `(e x) ^ (q + s) = (e x) ^ q e ^ s x ^ s` for an integer `s`. -/
theorem InterpretationLaws.scaled_pow_add_of_integer_exponent {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {e u q s : 𝕜}
    (hs : ∃ k : ℤ, s = k) (h : P.powDefined (e * u) q) :
    P.powDefined e s ∧ P.powDefined (e * u) (q + s) ∧ P.pow (e * u) (q + s) = P.pow (e * u) q * (P.pow e s * P.pow u s) := by
  obtain ⟨k, rfl⟩ := hs
  have h0 := L.pow.ne_zero _ _ h
  have h1 := L.shift (e := q + k) 1 k h rfl (by push_cast; ring) rfl
  refine ⟨L.pow.int_defined _ _ (left_ne_zero_of_mul h0), h1.1, ?_⟩
  rw [L.pow.pow_int, L.pow.pow_int, ← mul_zpow]
  simpa using h1.2

/-- `(e x) ^ (q + s) = (e x) ^ q e ^ s x ^ s` over ℝ for positive `e` and `x`. -/
theorem scaled_pow_add_real_of_pos (E : HeadInterpretation ℝ) {e u q s : ℝ} (he : 0 < e) (hu : 0 < u) :
    (PowerExtension.realWithHeads E).powDefined e s ∧ (PowerExtension.realWithHeads E).powDefined (e * u) (q + s) ∧
      (PowerExtension.realWithHeads E).pow (e * u) (q + s) =
        (PowerExtension.realWithHeads E).pow (e * u) q * ((PowerExtension.realWithHeads E).pow e s * (PowerExtension.realWithHeads E).pow u s) := by
  refine ⟨.inl he, .inl (mul_pos he hu), ?_⟩
  change (e * u) ^ (q + s) = (e * u) ^ q * (e ^ s * u ^ s)
  rw [Real.rpow_add (mul_pos he hu), ← Real.mul_rpow he.le hu.le]

theorem hasStrictDerivAt_square {𝕜 : Type} [NontriviallyNormedField 𝕜] (v : 𝕜) : HasStrictDerivAt (fun w : 𝕜 => w ^ 2) (2 * v) v := by
  have := (hasStrictDerivAt_id v).mul (hasStrictDerivAt_id v)
  refine (this.congr_deriv (by simp only [id]; ring)).congr_of_eventuallyEq (.of_forall fun w => (pow_two w).symm)
section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The greatest common divisor `k` of `m + 1` and `n`, with both as multiples of `k`. -/
theorem exists_gcd_factorization_of_integers (G : I.ext.GivesMeaning ⟨"arith1", "gcd"⟩ Heads.gcdMeaning) {m n : 𝕜} (hm : ∃ i : ℤ, m = i) (hn : ∃ i : ℤ, n = i)
    (h0 : ¬m + 1 = 0 ∨ ¬n = 0) : ∃ k j l : ℤ, (k : 𝕜) ≠ 0 ∧ I.ext.headDefined ⟨"arith1", "gcd"⟩ [m + 1, n] ∧
      I.ext.head ⟨"arith1", "gcd"⟩ [m + 1, n] = k ∧ m + 1 = k * j ∧ n = k * l := by
  obtain ⟨i, rfl⟩ := hm
  obtain ⟨l, rfl⟩ := hn
  obtain ⟨h1, h2⟩ := G [(i : 𝕜) + 1, (l : 𝕜)]
  obtain ⟨j', hj⟩ := Int.gcd_dvd_left (i + 1) l
  obtain ⟨l', hl⟩ := Int.gcd_dvd_right (i + 1) l
  have hi : (i : 𝕜) + 1 = ((i + 1 : ℤ) : 𝕜) := by push_cast; ring
  refine ⟨Int.gcd (i + 1) l, j', l', ?_, h2.2 ⟨⟨i + 1, hi.symm⟩, l, rfl⟩, ?_, ?_, ?_⟩
  · intro h
    have h3 : Int.gcd (i + 1) l = 0 := by exact_mod_cast h
    obtain ⟨h4, h5⟩ := Int.gcd_eq_zero_iff.1 h3
    rw [hi, h4, h5] at h0
    simp at h0
  · rw [h1, hi]
    simp only [Heads.intValue_cast]
    norm_cast
  · rw [hi]; exact_mod_cast congrArg (Int.cast : ℤ → 𝕜) hj
  · exact_mod_cast congrArg (Int.cast : ℤ → 𝕜) hl

/-- `x ^ e = (x ^ k) ^ (e / k)` for integers `k` and `e / k`. -/
theorem InterpretationLaws.zpow_pow_div_eq_pow (L : InterpretationLaws I P) {v e : 𝕜} {k i : ℤ} (k0 : (k : 𝕜) ≠ 0) (v0 : v ≠ 0) (he : e = k * i) :
    P.powDefined (v ^ k) (e * (k : 𝕜)⁻¹) ∧ P.pow (v ^ k) (e * (k : 𝕜)⁻¹) = P.pow v e := by
  have h : e * (k : 𝕜)⁻¹ = i := by rw [he]; field_simp
  refine ⟨h ▸ L.pow.int_defined _ _ (zpow_ne_zero k v0), ?_⟩
  rw [h, he, L.pow.pow_int, show (k : 𝕜) * i = ((k * i : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int, zpow_mul]

/-- `x ^ m = y ^ ((m + 1)/k - 1) x ^ (k - 1)` for `y = x ^ k` with integers. -/
theorem InterpretationLaws.pow_eq_pow_zpow_mul_zpow_mul_inv (L : InterpretationLaws I P) {v m : 𝕜} {k j : ℤ} (k0 : (k : 𝕜) ≠ 0) (v0 : v ≠ 0) (he : m + 1 = k * j) :
    P.powDefined (v ^ k) ((m + 1) * (k : 𝕜)⁻¹ + -1 * 1) ∧
      P.pow v m = P.pow (v ^ k) ((m + 1) * (k : 𝕜)⁻¹ + -1 * 1) * (v ^ k * v⁻¹) := by
  have h : (m + 1) * (k : 𝕜)⁻¹ + -1 * 1 = ((j - 1 : ℤ) : 𝕜) := by rw [he]; push_cast; field_simp; ring
  have h1 : m = ((k * (j - 1) + k + -1 : ℤ) : 𝕜) := by push_cast; linear_combination he
  refine ⟨h ▸ L.pow.int_defined _ _ (zpow_ne_zero k v0), ?_⟩
  rw [h, h1, L.pow.pow_int, L.pow.pow_int, zpow_add₀ v0, zpow_add₀ v0, zpow_mul, zpow_neg_one, mul_assoc]

theorem hasStrictDerivAt_zpow_of_ne_zero {v : 𝕜} (v0 : v ≠ 0) (k : ℤ) :
    HasStrictDerivAt (fun w : 𝕜 => w ^ k) (k * (v ^ k * v⁻¹)) v := by
  have := hasStrictDerivAt_zpow k v (.inl v0)
  rwa [zpow_sub_one₀ v0] at this
end

/-- `(e x) ^ m = ω x (x²) ^ ((m + 1)/2 - 1)` near a point over ℝ. -/
theorem exists_scaled_pow_eq_mul_sq_pow_real (E : HeadInterpretation ℝ) {e m t : ℝ} (h : ∀ᶠ y in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (e * y) m) :
    ∃ ω : ℝ, ∀ᶠ y in 𝓝 t, y ≠ 0 ∧ (PowerExtension.realWithHeads E).powDefined (y ^ 2) ((m + 1) * 2⁻¹ + -1 * 1) ∧
      (PowerExtension.realWithHeads E).pow (e * y) m = ω * (y * (PowerExtension.realWithHeads E).pow (y ^ 2) ((m + 1) * 2⁻¹ + -1 * 1)) := by
  obtain ⟨ω, hω⟩ := exists_eventually_pow_eq_const_mul_abs_pow_real E (u := fun y => e * y) (v := fun y => y) (c := e) (m := m) continuousAt_id
    (h.mono fun y hy => ⟨rfl, hy⟩)
  have t0 : t ≠ 0 := hω.self_of_nhds.1
  refine ⟨ω * (|t| / t), ?_⟩
  filter_upwards [hω, eventually_abs_eq_sign_mul t0] with y ⟨y0, _, h2⟩ ⟨_, h3⟩
  refine ⟨y0, .inl (by positivity), ?_⟩
  have hp : 0 < |y| := abs_pos.2 y0
  have h4 : (y ^ 2) ^ ((m + 1) * 2⁻¹ + -1 * 1) = |y| ^ (m - 1) := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]; congr 1; push_cast; ring
  have h5 : |y| ^ m = |y| * |y| ^ (m - 1) := by
    nth_rw 2 [← Real.rpow_one |y|]
    rw [← Real.rpow_add hp]; congr 1; ring
  rw [h2]
  change ω * |y| ^ m = ω * (|t| / t) * (y * (y ^ 2) ^ ((m + 1) * 2⁻¹ + -1 * 1))
  rw [h4, h5, h3]; ring

theorem sq_cpow_of_re_pos {w : ℂ} (hw : 0 < w.re) (s : ℂ) : (w ^ 2) ^ s = w ^ (2 * s) := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hw)
  rw [abs_lt] at h
  have := Complex.cpow_nat_mul' (x := w) (n := 2) (by push_cast; linarith [h.1]) (by push_cast; linarith [h.2]) s
  simpa using this.symm

/-- `(e x) ^ m = ω x (x²) ^ ((m + 1)/2 - 1)` near a point over ℂ, off the branch cut of `x²`. -/
theorem exists_scaled_pow_eq_mul_sq_pow_complex (E : HeadInterpretation ℂ) {e m t : ℂ} (h : ∀ᶠ y in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (e * y) m ∧
      y ^ 2 ∈ Complex.slitPlane) :
    ∃ ω : ℂ, ∀ᶠ y in 𝓝 t, y ≠ 0 ∧ (PowerExtension.complexWithHeads E).powDefined (y ^ 2) ((m + 1) * 2⁻¹ + -1 * 1) ∧
      (PowerExtension.complexWithHeads E).pow (e * y) m = ω * (y * (PowerExtension.complexWithHeads E).pow (y ^ 2) ((m + 1) * 2⁻¹ + -1 * 1)) := by
  have tr : t.re ≠ 0 := fun h0 => by
    have h1 := h.self_of_nhds.2
    rw [Complex.mem_slitPlane_iff] at h1
    simp [pow_two, h0] at h1
    nlinarith [mul_self_nonneg t.im]
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℂ, σ * σ = 1 ∧ 0 < (σ * t).re := by
    rcases lt_or_gt_of_ne tr with h1 | h1
    · exact ⟨-1, by ring, by simpa using h1⟩
    · exact ⟨1, by ring, by simpa using h1⟩
  have hn : ∀ᶠ y in 𝓝 t, 0 < (σ * y).re :=
    (Complex.continuous_re.comp (continuous_const.mul continuous_id)).continuousAt.eventually_const_lt hs
  have e0 : e ≠ 0 := left_ne_zero_of_mul ((InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ h.self_of_nhds.1)
  have s0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ
  obtain ⟨ω, hω⟩ := exists_eventually_pow_eq_const_mul_pow_complex E (u := fun y => e * y) (v := fun y => σ * y) (c := e * σ) (m := m) (x := t)
    (by fun_prop) (mul_ne_zero e0 s0) (by
      filter_upwards [h, hn] with y hy h1
      exact ⟨by linear_combination (-e * y) * hσ, hy.1, .inl h1⟩)
  refine ⟨ω * σ, ?_⟩
  filter_upwards [h, hn, hω] with y hy h1 ⟨h2, _, h3⟩
  refine ⟨right_ne_zero_of_mul h2, .inl hy.2, ?_⟩
  have h4 : (y ^ 2) ^ ((m + 1) * 2⁻¹ + -1 * 1) = (σ * y) ^ (m - 1) := by
    rw [show y ^ 2 = (σ * y) ^ 2 by linear_combination (-y ^ 2) * hσ, sq_cpow_of_re_pos h1]; congr 1; ring
  rw [h3]
  change ω * (σ * y) ^ m = ω * σ * (y * (y ^ 2) ^ ((m + 1) * 2⁻¹ + -1 * 1))
  rw [h4, Complex.cpow_sub _ _ h2, Complex.cpow_one]
  have y1 := right_ne_zero_of_mul h2
  field_simp

end OSR.Toolkit
