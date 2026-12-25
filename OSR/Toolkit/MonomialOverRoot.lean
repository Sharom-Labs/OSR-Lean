module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RootSubstitution

@[expose] public section

/-!
# Substitution of `x^(n/k) / D^(1/k)`

For the denominator `k` of the exponent of `D = a + b x^n` and `y = x^(n/k) / D^(1/k)`, `y^k = x^n / D`.  The same for two
radicands with `D₁ D₂ = a₁ a₂ + b₁ b₂ x^(2 n)`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `y = w / R` for a root `w` of a monomial `X = w^k` and a root `R` of `D = a + b X = R^k`, near a point `v ≠ 0`:
`w' = (N/k) w / v` and `R' = (N/k) b X R / (v D)`. -/
structure RootQuotient {𝕜 : Type} [RCLike 𝕜] (wf Rf : 𝕜 → 𝕜) (a b N D X v : 𝕜) (k : ℕ) : Prop where
  k0 : (k : 𝕜) ≠ 0
  N0 : N ≠ 0
  a0 : a ≠ 0
  v0 : v ≠ 0
  w0 : wf v ≠ 0
  R0 : Rf v ≠ 0
  D0 : D ≠ 0
  hw : wf v ^ k = X
  hR : Rf v ^ k = D
  hD : D = a + b * X
  dw : HasStrictDerivAt wf (N * (k : 𝕜)⁻¹ * wf v * v⁻¹) v
  dR : HasStrictDerivAt Rf (N * (k : 𝕜)⁻¹ * (b * X) * Rf v * v⁻¹ * D⁻¹) v

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
variable {wf Rf : 𝕜 → 𝕜} {a b N D X v : 𝕜} {k : ℕ}

theorem RootQuotient.ne_zero (r : RootQuotient wf Rf a b N D X v k) : wf v * (Rf v)⁻¹ ≠ 0 :=
  mul_ne_zero r.w0 (inv_ne_zero r.R0)

theorem RootQuotient.pow (r : RootQuotient wf Rf a b N D X v k) : (wf v * (Rf v)⁻¹) ^ k = X * D⁻¹ := by
  rw [mul_pow, inv_pow, r.hw, r.hR]

theorem RootQuotient.one_sub (r : RootQuotient wf Rf a b N D X v k) :
    1 + -1 * b * (wf v * (Rf v)⁻¹) ^ k = a * D⁻¹ := by
  rw [r.pow, eq_mul_inv_iff_mul_eq₀ r.D0]
  have := r.D0
  field_simp
  rw [r.hD]
  ring

theorem RootQuotient.deriv (r : RootQuotient wf Rf a b N D X v k) :
    HasStrictDerivAt (fun u => wf u * (Rf u)⁻¹) (N * (k : 𝕜)⁻¹ * a * (wf v * (Rf v)⁻¹) * v⁻¹ * D⁻¹) v ∧
      N * (k : 𝕜)⁻¹ * a * (wf v * (Rf v)⁻¹) * v⁻¹ * D⁻¹ ≠ 0 := by
  have h1 := r.R0; have h2 := r.D0; have h3 := r.v0; have h4 := r.k0
  refine ⟨(r.dw.mul ((hasStrictDerivAt_inv r.R0).comp v r.dR)).congr_deriv ?_, ?_⟩
  · have h5 : a = D - b * X := by rw [r.hD]; ring
    simp only [Function.comp]
    rw [h5]
    field_simp
    ring
  · have := r.N0; have := r.a0; have := r.w0
    simp only [mul_ne_zero_iff, ne_eq, inv_eq_zero, not_false_eq_true, and_self, *]

/-- The integrand after the substitution: `R^e w^j / v = (k a^s / N) (y^(j - 1) / (a/D)^(s + 1)) y'` for `k s = e + j`. -/
theorem RootQuotient.integrand (r : RootQuotient wf Rf a b N D X v k) {s j e : ℤ} (h : k * s = e + j) :
    wf v ^ j * v⁻¹ * Rf v ^ e = k * a ^ s * N⁻¹ * ((wf v * (Rf v)⁻¹) ^ (j - 1) * ((a * D⁻¹) ^ (s + 1))⁻¹ *
      (N * (k : 𝕜)⁻¹ * a * (wf v * (Rf v)⁻¹) * v⁻¹ * D⁻¹)) := by
  have h1 := r.R0; have h2 := r.D0; have h3 := r.v0; have h4 := r.k0; have h5 := r.N0; have h6 := r.a0; have h7 := r.w0
  have hs : D ^ s = Rf v ^ e * Rf v ^ j := by rw [← r.hR, ← zpow_natCast, ← zpow_mul, h, zpow_add₀ h1]
  have hj := zpow_ne_zero j h1
  have has := zpow_ne_zero s h6
  have hwj := zpow_ne_zero j h7
  have hDs := zpow_ne_zero s h2
  rw [zpow_sub_one₀ r.ne_zero, zpow_add_one₀ (mul_ne_zero h6 (inv_ne_zero h2)), mul_zpow, mul_zpow, inv_zpow, inv_zpow]
  have : Rf v ^ e = D ^ s * (Rf v ^ j)⁻¹ := by rw [hs, mul_inv_cancel_right₀ hj]
  rw [this]
  generalize D ^ s = S at *
  generalize Rf v ^ j = T at *
  generalize wf v ^ j = W at *
  generalize a ^ s = A at *
  field_simp

/-- The exponents: with `s = p + (m + 1)/n` an integer and `k` the denominator of `p`, `w = v^(n/k)` has a value where
`v^m` and `v^n` have one, `w^k = v^n`, and `w^(k s - k p) = v^(m + 1)`. -/
theorem InterpretationLaws.pow_div_den_defined_and_pow_eq (L : InterpretationLaws I P) {m n : 𝕜} {q : ℚ} {s : ℤ} (n0 : n ≠ 0) (hm : P.powDefined v m)
    (hn : P.powDefined v n) (hs : (q : 𝕜) + (m + 1) * n⁻¹ = s) :
    P.powDefined v (n * (q.den : 𝕜)⁻¹) ∧ P.pow v (n * (q.den : 𝕜)⁻¹) ^ q.den = P.pow v n ∧
      P.pow v (n * (q.den : 𝕜)⁻¹) ^ ((q.den : ℤ) * s - q.num) = P.pow v m * v := by
  have v0 := L.pow.ne_zero _ _ hn
  have k0 : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hq : (q : 𝕜) * q.den = q.num := by rw [Rat.cast_def]; field_simp
  obtain ⟨i, t, hit⟩ : IsCoprime q.num (q.den : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd] using q.reduced)
  have hit' : (i : 𝕜) * q.num + t * q.den = 1 := by exact_mod_cast hit
  have hm1 : m + 1 = n * (s - q) := by rw [← hs]; field_simp; ring
  have hd : P.powDefined v (n * (q.den : 𝕜)⁻¹) := by
    have h1 := (L.alg.mul_int _ _ (i * s + t) hn).1
    have h2 := (L.alg.mul_int _ _ (-i) hm).1
    refine L.pow.defined_of_eq_add_int (-i) (L.alg.add _ _ _ h1 h2).1 ?_
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ k0]
    linear_combination ((q.den : 𝕜) * i) * hm1 + (-i * n) * hq + (-n) * hit'
  refine ⟨hd, ?_, ?_⟩
  · have := (L.alg.mul_int _ _ q.den hd).2
    rw [zpow_natCast] at this
    rw [← this, Int.cast_natCast, inv_mul_cancel_right₀ k0]
  · rw [← (L.alg.mul_int _ _ _ hd).2, L.pow.pow_eq_pow_mul_zpow (p := m) 1 v0 _, zpow_one]
    push_cast
    rw [hm1, ← hq]
    field_simp

/-- `u^p = (u^(1/k))^(k p)` for the denominator `k` of `p`. -/
theorem InterpretationLaws.pow_eq_root_zpow_of_rational (L : InterpretationLaws I P) {u p : 𝕜} {q : ℚ} (hq : p = q) (h : P.powDefined u p) :
    P.pow u p = P.pow u (q.den : 𝕜)⁻¹ ^ q.num := by
  subst hq
  rw [← (L.alg.mul_int _ _ q.num (L.alg.root_defined L.pow h)).2, inv_mul_eq_div, ← Rat.cast_def]

/-- `D^(1/k)` for `D = a + b v^n`. -/
theorem InterpretationLaws.rootQuotient (L : InterpretationLaws I P) {m n p : 𝕜} {q : ℚ} {s : ℤ} (hq : p = q) (n0 : n ≠ 0) (a0 : a ≠ 0)
    (hm : P.powDefined v m) (hn : P.powDefined v n) (hD : P.powDefined (a + b * P.pow v n) p)
    (hs : p + (m + 1) * n⁻¹ = s) :
    RootQuotient (fun u => P.pow u (n * (q.den : 𝕜)⁻¹)) (fun u => P.pow (a + b * P.pow u n) (q.den : 𝕜)⁻¹)
      a b n (a + b * P.pow v n) (P.pow v n) v q.den := by
  subst hq
  obtain ⟨h1, h2, -⟩ := L.pow_div_den_defined_and_pow_eq n0 hm hn hs
  have v0 := L.pow.ne_zero _ _ hn
  have hr := L.alg.root_defined L.pow hD
  have D0 := L.pow.ne_zero _ _ hD
  have k0 : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have e : ∀ {u r : 𝕜}, u ≠ 0 → P.pow u (r - 1) = P.pow u r * u⁻¹ := fun {u r} hu => by
    rw [L.pow.pow_eq_pow_mul_zpow (p := r) (-1) hu (by push_cast; ring), zpow_neg_one]
  have hR : P.pow (a + b * P.pow v n) (q.den : 𝕜)⁻¹ ^ q.den = a + b * P.pow v n := by
    have := (L.alg.mul_int _ _ q.den hr).2
    rwa [zpow_natCast, Int.cast_natCast, inv_mul_cancel₀ k0, L.pow.pow_one, eq_comm] at this
  refine ⟨k0, n0, a0, v0, L.alg.ne_zero _ _ h1, L.alg.ne_zero _ _ hr, D0, h2, hR, rfl, ?_, ?_⟩
  · refine (L.pow.hasStrictDerivAt h1).congr_deriv ?_
    rw [e v0]; ring
  · refine ((L.pow.hasStrictDerivAt hr).comp v (((L.pow.hasStrictDerivAt hn).const_mul b).const_add a)).congr_deriv ?_
    rw [e v0, e D0]; ring

/-- `D₁^(1/k) D₂^(1/k)` for `D₁ D₂ = a₁ a₂ + b₁ b₂ v^(2n)`. -/
theorem InterpretationLaws.rootQuotient_pair (L : InterpretationLaws I P) {m n p a₁ b₁ a₂ b₂ : 𝕜} {q : ℚ} {s : ℤ} (hq : p = q) (n0 : n ≠ 0)
    (a0 : a₁ * a₂ ≠ 0) (hab : a₂ * b₁ + a₁ * b₂ = 0) (hm : P.powDefined v m) (hn : P.powDefined v n)
    (hD₁ : P.powDefined (a₁ + b₁ * P.pow v n) p) (hD₂ : P.powDefined (a₂ + b₂ * P.pow v n) p)
    (hs : p + (m + 1) * (2 * n)⁻¹ = s) :
    RootQuotient (fun u => P.pow u (2 * n * (q.den : 𝕜)⁻¹))
      (fun u => P.pow (a₁ + b₁ * P.pow u n) (q.den : 𝕜)⁻¹ * P.pow (a₂ + b₂ * P.pow u n) (q.den : 𝕜)⁻¹)
      (a₁ * a₂) (b₁ * b₂) (2 * n) ((a₁ + b₁ * P.pow v n) * (a₂ + b₂ * P.pow v n)) (P.pow v (2 * n)) v q.den := by
  subst hq
  have n2 : 2 * n ≠ 0 := mul_ne_zero two_ne_zero n0
  have hx := L.alg.mul_int _ _ 2 hn
  rw [mul_comm] at hx
  push_cast at hx
  obtain ⟨h1, h2, -⟩ := L.pow_div_den_defined_and_pow_eq n2 hm hx.1 hs
  have v0 := L.pow.ne_zero _ _ hn
  have hr₁ := L.alg.root_defined L.pow hD₁
  have hr₂ := L.alg.root_defined L.pow hD₂
  have D₁0 := L.pow.ne_zero _ _ hD₁
  have D₂0 := L.pow.ne_zero _ _ hD₂
  have k0 : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have e : ∀ {u r : 𝕜}, u ≠ 0 → P.pow u (r - 1) = P.pow u r * u⁻¹ := fun {u r} hu => by
    rw [L.pow.pow_eq_pow_mul_zpow (p := r) (-1) hu (by push_cast; ring), zpow_neg_one]
  have hR : ∀ {u : 𝕜}, P.powDefined u (q.den : 𝕜)⁻¹ → P.pow u (q.den : 𝕜)⁻¹ ^ q.den = u := fun {u} hr => by
    have := (L.alg.mul_int _ _ q.den hr).2
    rwa [zpow_natCast, Int.cast_natCast, inv_mul_cancel₀ k0, L.pow.pow_one, eq_comm] at this
  refine ⟨k0, n2, a0, v0, L.alg.ne_zero _ _ h1, mul_ne_zero (L.alg.ne_zero _ _ hr₁) (L.alg.ne_zero _ _ hr₂),
    mul_ne_zero D₁0 D₂0, h2, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, hR hr₁, hR hr₂]
  · rw [hx.2, zpow_two]
    linear_combination (P.pow v n) * hab
  · refine (L.pow.hasStrictDerivAt h1).congr_deriv ?_
    rw [e v0]; ring
  · refine (((L.pow.hasStrictDerivAt hr₁).comp v (((L.pow.hasStrictDerivAt hn).const_mul b₁).const_add a₁)).mul
      ((L.pow.hasStrictDerivAt hr₂).comp v (((L.pow.hasStrictDerivAt hn).const_mul b₂).const_add a₂))).congr_deriv ?_
    simp only [Function.comp]
    rw [e v0, e D₁0, e D₂0, hx.2, zpow_two]
    generalize P.pow (a₁ + b₁ * P.pow v n) (q.den : 𝕜)⁻¹ = R₁ at *
    generalize P.pow (a₂ + b₂ * P.pow v n) (q.den : 𝕜)⁻¹ = R₂ at *
    generalize P.pow v n = X at *
    have hd : b₁ * (a₂ + b₂ * X) + b₂ * (a₁ + b₁ * X) = 2 * b₁ * b₂ * X := by linear_combination hab
    generalize a₁ + b₁ * X = D₁ at *
    generalize a₂ + b₂ * X = D₂ at *
    field_simp
    linear_combination (R₁ * X * R₂) * hd
end

end OSR.Toolkit
