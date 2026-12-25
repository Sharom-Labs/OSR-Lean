module

public import OSR.HeadSemantics

@[expose] public section

/-!
# Real powers of powers with arbitrary bases

`RealPowerIsDefined u p` is the meaning of "`u ^ p` is defined" over ℝ in the extension.  The lemmas compute
`(a u ^ p) ^ q` and `(v ^ m w ^ n) ^ q` where the signs of `u`, `v` and `w` are not known: an even
power hides the sign of its base, so the exponents of the result must be even as well.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- `u ^ p` is defined: the base is positive, or it is not zero and the exponent is an integer. -/
def RealPowerIsDefined (u p : ℝ) : Prop := 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)

namespace RealPowerIsDefined

variable {u v w a p q m n : ℝ}

theorem ne_zero (h : RealPowerIsDefined u p) : u ≠ 0 := h.elim (fun h => h.ne') fun h => h.1

theorem exists_int_of_not_pos (h : RealPowerIsDefined u p) (hu : ¬ 0 < u) : ∃ k : ℤ, p = k := (h.resolve_left hu).2

theorem pos (h : RealPowerIsDefined u p) (hp : ¬ ∃ k : ℤ, p = k) : 0 < u := h.resolve_right fun h => hp h.2

theorem pow_ne (h : RealPowerIsDefined u p) : u ^ p ≠ 0 := by
  rcases h with h | ⟨h, k, rfl⟩
  · exact (Real.rpow_pos_of_pos h p).ne'
  · rw [Real.rpow_intCast]
    exact zpow_ne_zero k h

theorem add (h : RealPowerIsDefined u p) (h' : RealPowerIsDefined u q) : u ^ (p + q) = u ^ p * u ^ q := by
  by_cases hu : 0 < u
  · exact Real.rpow_add hu p q
  obtain ⟨i, rfl⟩ := h.exists_int_of_not_pos hu
  obtain ⟨j, rfl⟩ := h'.exists_int_of_not_pos hu
  rw [show (i : ℝ) + j = ((i + j : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
    Real.rpow_intCast, Real.rpow_intCast, zpow_add₀ h.ne_zero]

/-- The integer power of a power. -/
theorem zpow (h : RealPowerIsDefined u p) (k : ℤ) : (u ^ p) ^ (k : ℝ) = u ^ (p * k) := by
  by_cases hu : 0 < u
  · exact (Real.rpow_mul hu.le p k).symm
  obtain ⟨i, rfl⟩ := h.exists_int_of_not_pos hu
  rw [show (i : ℝ) * k = ((i * k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
    Real.rpow_intCast, Real.rpow_intCast, zpow_mul]

theorem mul_int (h : RealPowerIsDefined u p) (k : ℤ) : RealPowerIsDefined u (p * k) :=
  h.imp id fun h => ⟨h.1, h.2.elim fun i e => ⟨i * k, by rw [e]; push_cast; ring⟩⟩

/-- A negative base to an integer power. -/
theorem rpow_int_of_neg_base (hu : u < 0) (k : ℤ) : u ^ (k : ℝ) = (-1) ^ k * (-u) ^ (k : ℝ) := by
  rw [Real.rpow_intCast, Real.rpow_intCast, ← mul_zpow]
  congr 1
  ring

theorem rpow_even_of_neg_base (hu : u < 0) {k : ℤ} (hk : Even k) : u ^ (k : ℝ) = (-u) ^ (k : ℝ) := by
  rw [rpow_int_of_neg_base hu, hk.neg_one_zpow, one_mul]

theorem rpow_odd_of_neg_base (hu : u < 0) {k : ℤ} (hk : Odd k) : u ^ (k : ℝ) = -(-u) ^ (k : ℝ) := by
  rw [rpow_int_of_neg_base hu, hk.neg_one_zpow, neg_one_mul]

/-- The power `q` of a positive power `v ^ m`. -/
theorem rpow_rpow_of_rpow_pos (h : RealPowerIsDefined v m) (hV : 0 < v ^ m)
    (he : ∀ j : ℤ, m = j → Even j → ∃ i : ℤ, m * q = i ∧ Even i) :
    RealPowerIsDefined v (m * q) ∧ (v ^ m) ^ q = v ^ (m * q) := by
  by_cases hv : 0 < v
  · exact ⟨.inl hv, (Real.rpow_mul hv.le m q).symm⟩
  obtain ⟨j, rfl⟩ := h.exists_int_of_not_pos hv
  have hv' : v < 0 := lt_of_le_of_ne (not_lt.1 hv) h.ne_zero
  have hj : Even j := by
    by_contra hj
    rw [rpow_odd_of_neg_base hv' (Int.not_even_iff_odd.1 hj)] at hV
    linarith [Real.rpow_pos_of_pos (neg_pos.2 hv') (j : ℝ)]
  obtain ⟨i, hi, hi'⟩ := he j rfl hj
  refine ⟨.inr ⟨h.ne_zero, i, hi⟩, ?_⟩
  rw [rpow_even_of_neg_base hv' hj, ← Real.rpow_mul (neg_pos.2 hv').le, hi, rpow_even_of_neg_base hv' hi']

/-- The sign of `v` and the parity of `m` from `v ^ m < 0`. -/
theorem neg_and_odd_of_rpow_neg (h : RealPowerIsDefined v m) (hV : v ^ m < 0) : v < 0 ∧ ∃ j : ℤ, m = j ∧ Odd j := by
  by_cases hv : 0 < v
  · exact absurd hV (Real.rpow_pos_of_pos hv m).not_gt
  obtain ⟨j, rfl⟩ := h.exists_int_of_not_pos hv
  have hv' : v < 0 := lt_of_le_of_ne (not_lt.1 hv) h.ne_zero
  refine ⟨hv', j, rfl, Int.not_even_iff_odd.1 fun hj => ?_⟩
  rw [rpow_even_of_neg_base hv' hj] at hV
  exact absurd hV (Real.rpow_pos_of_pos (neg_pos.2 hv') _).not_gt

/-- **The power of a product of two powers**, `(v ^ m w ^ n) ^ q = v ^ (m q) w ^ (n q)`, for bases of
any sign: where an even exponent hides the sign of a base, its exponent in the result must be even,
and if both exponents are odd, those in the result must be integers. -/
theorem product_pow (h₁ : RealPowerIsDefined v m) (h₂ : RealPowerIsDefined w n) (h : RealPowerIsDefined (v ^ m * w ^ n) q)
    (hm : (∃ k : ℤ, q = k) ∨ ∀ j : ℤ, m = j → Even j → ∃ i : ℤ, m * q = i ∧ Even i)
    (hn : (∃ k : ℤ, q = k) ∨ ∀ j : ℤ, n = j → Even j → ∃ i : ℤ, n * q = i ∧ Even i)
    (ho : (∃ k : ℤ, q = k) ∨ ∀ i j : ℤ, m = i → n = j → Odd i → Odd j →
      (∃ s : ℤ, m * q = s) ∧ ∃ t : ℤ, n * q = t) :
    RealPowerIsDefined v (m * q) ∧ RealPowerIsDefined w (n * q) ∧
      (v ^ m * w ^ n) ^ q = v ^ (m * q) * w ^ (n * q) := by
  by_cases hq : ∃ k : ℤ, q = k
  · obtain ⟨k, rfl⟩ := hq
    refine ⟨h₁.mul_int k, h₂.mul_int k, ?_⟩
    rw [← h₁.zpow, ← h₂.zpow, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]
  replace hm := hm.resolve_left hq
  replace hn := hn.resolve_left hq
  replace ho := ho.resolve_left hq
  have hp := h.pos hq
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hp with ⟨hV, hW⟩ | ⟨hV, hW⟩
  · obtain ⟨d₁, e₁⟩ := h₁.rpow_rpow_of_rpow_pos hV hm
    obtain ⟨d₂, e₂⟩ := h₂.rpow_rpow_of_rpow_pos hW hn
    exact ⟨d₁, d₂, by rw [Real.mul_rpow hV.le hW.le, e₁, e₂]⟩
  · obtain ⟨hv, i, rfl, hi⟩ := h₁.neg_and_odd_of_rpow_neg hV
    obtain ⟨hw, j, rfl, hj⟩ := h₂.neg_and_odd_of_rpow_neg hW
    obtain ⟨⟨s, hs⟩, t, ht⟩ := ho i j rfl rfl hi hj
    refine ⟨.inr ⟨hv.ne, s, hs⟩, .inr ⟨hw.ne, t, ht⟩, ?_⟩
    have hst : j * s = i * t := by
      have : (j : ℝ) * s = i * t := by rw [← hs, ← ht]; ring
      exact_mod_cast this
    have hE : Even (s + t) := by
      have h1 : Even (j * s + i * t) := by rw [hst]; exact ⟨i * t, rfl⟩
      rcases Int.even_or_odd s with a | a <;> rcases Int.even_or_odd t with b | b
      · exact a.add b
      · exact absurd h1 (Int.not_even_iff_odd.2 ((a.mul_left j).add_odd (hi.mul b)))
      · exact absurd h1 (Int.not_even_iff_odd.2 ((hj.mul a).add_even (b.mul_left i)))
      · exact a.add_odd b
    have a₁ := (Real.rpow_pos_of_pos (neg_pos.2 hv) (i : ℝ)).le
    have a₂ := (Real.rpow_pos_of_pos (neg_pos.2 hw) (j : ℝ)).le
    have e : ((-1 : ℝ)) ^ s * (-1) ^ t = 1 := by
      rw [← zpow_add₀ (by norm_num), hE.neg_one_zpow]
    rw [rpow_odd_of_neg_base hv hi, rpow_odd_of_neg_base hw hj, neg_mul_neg, Real.mul_rpow a₁ a₂,
      ← Real.rpow_mul (neg_pos.2 hv).le, ← Real.rpow_mul (neg_pos.2 hw).le, hs, ht, rpow_int_of_neg_base hv,
      rpow_int_of_neg_base hw]
    linear_combination -((-v) ^ (s : ℝ) * (-w) ^ (t : ℝ)) * e

/-- `(a v) ^ p` for `a > 0` or an integer `p`. -/
theorem const_mul (h : RealPowerIsDefined (a * v) p) (ha : (∃ k : ℤ, p = k) ∨ 0 < a) :
    RealPowerIsDefined v p ∧ (a * v) ^ p = a ^ p * v ^ p := by
  have h₀ := mul_ne_zero_iff.1 h.ne_zero
  by_cases hp : ∃ k : ℤ, p = k
  · obtain ⟨k, rfl⟩ := hp
    exact ⟨.inr ⟨h₀.2, k, rfl⟩, by
      rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]⟩
  have ha := ha.resolve_left hp
  have hv := (mul_pos_iff_of_pos_left ha).1 (h.pos hp)
  exact ⟨.inl hv, Real.mul_rpow ha.le hv.le⟩

open Classical in
/-- The factor `g` in `(a v ^ p) ^ q = g v ^ (p q)`. -/
noncomputable def nestedFactor (a p q : ℝ) : ℝ :=
  if 0 < a ∨ ∃ k : ℤ, q = k then a ^ q else (-a) ^ q * (-1) ^ (p * q)

/-- **The power of a multiple of a power**, `(a v ^ p) ^ q = g v ^ (p q)` with a factor `g` that does
not depend on `v`, for a base `v` of any sign. -/
theorem nested (h : RealPowerIsDefined v p) (hV : RealPowerIsDefined (a * v ^ p) q)
    (hp : (∃ k : ℤ, q = k) ∨ ∀ j : ℤ, p = j → Even j → ∃ i : ℤ, p * q = i ∧ Even i)
    (ha : (∃ k : ℤ, q = k) ∨ 0 < a ∨ ∀ j : ℤ, p = j → ∃ i : ℤ, p * q = i) :
    RealPowerIsDefined v (p * q) ∧ (a * v ^ p) ^ q = nestedFactor a p q * v ^ (p * q) := by
  by_cases hq : ∃ k : ℤ, q = k
  · rw [nestedFactor, ite_eq_left (.inr hq)]
    obtain ⟨k, rfl⟩ := hq
    refine ⟨h.mul_int k, ?_⟩
    rw [← h.zpow, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]
  replace hp := hp.resolve_left hq
  replace ha := ha.resolve_left hq
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos (hV.pos hq) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain ⟨d, e⟩ := h.rpow_rpow_of_rpow_pos h₂ hp
    rw [nestedFactor, ite_eq_left (.inl h₁)]
    exact ⟨d, by rw [Real.mul_rpow h₁.le h₂.le, e]⟩
  · obtain ⟨hv, j, rfl, hj⟩ := h.neg_and_odd_of_rpow_neg h₂
    obtain ⟨s, hs⟩ := ha.resolve_left h₁.not_gt j rfl
    refine ⟨.inr ⟨hv.ne, s, hs⟩, ?_⟩
    have h₃ := (Real.rpow_pos_of_pos (neg_pos.2 hv) (j : ℝ)).le
    have e : ((-1 : ℝ)) ^ s * (-1) ^ s = 1 := by
      rw [← mul_zpow]
      norm_num
    rw [nestedFactor, ite_eq_right (not_or.2 ⟨h₁.not_gt, hq⟩), rpow_odd_of_neg_base hv hj, mul_neg, ← neg_mul,
      Real.mul_rpow (neg_pos.2 h₁).le h₃, ← Real.rpow_mul (neg_pos.2 hv).le, hs, rpow_int_of_neg_base hv,
      Real.rpow_intCast (-1)]
    linear_combination -((-a) ^ q * (-v) ^ (s : ℝ)) * e

/-! ### The factors of the rules

Each lemma gives, for an integer `k`, what a rule `C(x) ∫ H dx` needs where its integrand has a value:
the powers of the result are defined, the factor `C` is a constant that does not depend on the bases
of unknown sign, and `C H` is the integrand. -/

theorem sub_int (h : RealPowerIsDefined u p) (k : ℤ) : RealPowerIsDefined u (p + -1 * k) :=
  h.imp id fun h => ⟨h.1, h.2.elim fun i e => ⟨i - k, by rw [e]; push_cast; ring⟩⟩

theorem of_int_exponent (hu : u ≠ 0) (k : ℤ) : RealPowerIsDefined u k := .inr ⟨hu, k, rfl⟩

/-- `u ^ p = u ^ (p - k) u ^ k`. -/
theorem split (h : RealPowerIsDefined u p) (k : ℤ) : u ^ p = u ^ (p + -1 * k) * u ^ (k : ℝ) := by
  rw [← (h.sub_int k).add (of_int_exponent h.ne_zero k)]
  congr 1
  ring

theorem int_sub_int (k : ℤ) (h : ∃ i : ℤ, p = i) : ∃ i : ℤ, p + -1 * k = i :=
  h.elim fun i e => ⟨i - k, by rw [e]; push_cast; ring⟩

/-- `(a v) ^ p` with the factor `a ^ k (a v) ^ (p - k) / v ^ (p - k)`. -/
theorem const_rule (k : ℤ) (h : RealPowerIsDefined (a * v) p) (ha : (∃ i : ℤ, p = i) ∨ 0 < a) :
    a ≠ 0 ∧ RealPowerIsDefined v p ∧ RealPowerIsDefined v (p + -1 * k) ∧
      a ^ (k : ℝ) * (a * v) ^ (p + -1 * k) * (v ^ (p + -1 * k))⁻¹ =
        a ^ (k : ℝ) * a ^ (p + -1 * k) ∧
      a ^ (k : ℝ) * (a * v) ^ (p + -1 * k) * (v ^ (p + -1 * k))⁻¹ * v ^ p = (a * v) ^ p := by
  have h₀ := mul_ne_zero_iff.1 h.ne_zero
  obtain ⟨d, -⟩ := h.const_mul ha
  obtain ⟨d', e'⟩ := (h.sub_int k).const_mul (ha.imp_left (int_sub_int k))
  have e : a ^ (k : ℝ) * (a * v) ^ (p + -1 * k) * (v ^ (p + -1 * k))⁻¹ =
      a ^ (k : ℝ) * a ^ (p + -1 * k) := by
    rw [e', mul_assoc, mul_assoc, mul_inv_cancel₀ d'.pow_ne, mul_one]
  refine ⟨h₀.1, d, d', e, ?_⟩
  rw [e, h.split k, e', d.split k, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast,
    mul_zpow]
  ring

/-- `(a v ^ p) ^ n` with the factor `a ^ k (a v ^ p) ^ (n - k) / v ^ (p (n - k))`. -/
theorem nested_rule (k : ℤ) (h : RealPowerIsDefined v p) (hV : RealPowerIsDefined (a * v ^ p) n)
    (h₁ : (∃ i : ℤ, n = i) ∨ (∃ i : ℤ, n * p * 2⁻¹ = i) ∨ (¬ ∃ i : ℤ, p = i) ∨
      ∃ i : ℤ, (p + 1) * 2⁻¹ = i)
    (h₂ : (∃ i : ℤ, n = i) ∨ (∃ i : ℤ, n * p = i) ∨ (¬ ∃ i : ℤ, p = i) ∨ 0 < a) :
    a ≠ 0 ∧ RealPowerIsDefined v (n * p) ∧ RealPowerIsDefined v (p * (n + -1 * k)) ∧
      a ^ (k : ℝ) * (a * v ^ p) ^ (n + -1 * k) * (v ^ (p * (n + -1 * k)))⁻¹ =
        a ^ (k : ℝ) * nestedFactor a p (n + -1 * k) ∧
      a ^ (k : ℝ) * (a * v ^ p) ^ (n + -1 * k) * (v ^ (p * (n + -1 * k)))⁻¹ * v ^ (n * p) =
        (a * v ^ p) ^ n := by
  have c₁ : (∃ i : ℤ, n + -1 * k = i) ∨ ∀ j : ℤ, p = j → Even j →
      ∃ i : ℤ, p * (n + -1 * k) = i ∧ Even i := by
    rcases h₁ with h | ⟨i, h⟩ | h | ⟨i, h⟩
    · exact .inl (int_sub_int k h)
    · refine .inr fun j hj hj' => ⟨2 * i - j * k, ?_, (even_two_mul i).sub (hj'.mul_right k)⟩
      rw [hj] at h ⊢
      push_cast
      linear_combination 2 * h
    · exact .inr fun j hj => absurd ⟨j, hj⟩ h
    · refine .inr fun j hj hj' => ?_
      obtain ⟨l, rfl⟩ := hj'
      have : l + l + 1 = 2 * i := by
        have h : ((l + l : ℤ) : ℝ) + 1 = 2 * i := by rw [← hj]; linear_combination 2 * h
        exact_mod_cast h
      omega
  have c₂ : (∃ i : ℤ, n + -1 * k = i) ∨ 0 < a ∨ ∀ j : ℤ, p = j →
      ∃ i : ℤ, p * (n + -1 * k) = i := by
    rcases h₂ with h | ⟨i, h⟩ | h | h
    · exact .inl (int_sub_int k h)
    · refine .inr (.inr fun j hj => ⟨i - j * k, ?_⟩)
      rw [hj] at h ⊢
      push_cast
      linear_combination h
    · exact .inr (.inr fun j hj => absurd ⟨j, hj⟩ h)
    · exact .inr (.inl h)
  have h₀ := mul_ne_zero_iff.1 hV.ne_zero
  obtain ⟨d, e⟩ := h.nested (hV.sub_int k) c₁ c₂
  have hk := h.mul_int k
  have hd := d.pow_ne
  have ep : n * p = p * (n + -1 * k) + p * k := by ring
  have es : v ^ (n * p) = v ^ (p * (n + -1 * k)) * v ^ (p * k) := by rw [ep, d.add hk]
  have dn : RealPowerIsDefined v (n * p) := by
    rcases d with d | ⟨d, i, hi⟩
    · exact .inl d
    rcases hk with hk | ⟨-, j, hj⟩
    · exact .inl hk
    exact .inr ⟨d, i + j, by rw [ep, hi, hj]; push_cast; ring⟩
  refine ⟨h₀.1, dn, d, ?_, ?_⟩
  · rw [e, mul_assoc, mul_assoc, mul_inv_cancel₀ hd, mul_one]
  · rw [hV.split k, es, Real.rpow_intCast (a * v ^ p), mul_zpow, ← Real.rpow_intCast (v ^ p),
      h.zpow, Real.rpow_intCast a]
    calc _ = a ^ k * (a * v ^ p) ^ (n + -1 * (k : ℝ)) * v ^ (p * k) *
          ((v ^ (p * (n + -1 * (k : ℝ))))⁻¹ * v ^ (p * (n + -1 * (k : ℝ)))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hd]; ring

/-- `(v ^ m w ^ n) ^ p` with the factor `(v ^ m w ^ n) ^ (p - k) / (v ^ (m (p - k)) w ^ (n (p - k)))`,
which is `1`. -/
theorem product_rule (k : ℤ) (h₁ : RealPowerIsDefined v m) (h₂ : RealPowerIsDefined w n) (h : RealPowerIsDefined (v ^ m * w ^ n) p)
    (hm : (∃ i : ℤ, p = i) ∨ (¬ ∃ i : ℤ, m * 2⁻¹ = i) ∨ ∃ i : ℤ, m * p * 2⁻¹ = i)
    (hn : (∃ i : ℤ, p = i) ∨ (¬ ∃ i : ℤ, n * 2⁻¹ = i) ∨ ∃ i : ℤ, n * p * 2⁻¹ = i)
    (o₁ : (∃ i : ℤ, p = i) ∨ (¬ ∃ i : ℤ, (m + 1) * 2⁻¹ = i) ∨ (¬ ∃ i : ℤ, (n + 1) * 2⁻¹ = i) ∨
      ∃ i : ℤ, m * p = i)
    (o₂ : (∃ i : ℤ, p = i) ∨ (¬ ∃ i : ℤ, (m + 1) * 2⁻¹ = i) ∨ (¬ ∃ i : ℤ, (n + 1) * 2⁻¹ = i) ∨
      ∃ i : ℤ, n * p = i) :
    (RealPowerIsDefined v (m * p) ∧ RealPowerIsDefined w (n * p)) ∧
      (RealPowerIsDefined v (m * (p + -1 * k)) ∧ RealPowerIsDefined w (n * (p + -1 * k))) ∧
      (v ^ m * w ^ n) ^ (p + -1 * k) *
        (v ^ (m * (p + -1 * k)) * w ^ (n * (p + -1 * k)))⁻¹ = 1 ∧
      v ^ (m * p) * w ^ (n * p) = (v ^ m * w ^ n) ^ p := by
  have E : ∀ l : ℤ, ∀ {t : ℝ}, ((∃ i : ℤ, p = i) ∨ (¬ ∃ i : ℤ, t * 2⁻¹ = i) ∨
      ∃ i : ℤ, t * p * 2⁻¹ = i) → (∃ i : ℤ, p + -1 * l = i) ∨ ∀ j : ℤ, t = j → Even j →
        ∃ i : ℤ, t * (p + -1 * l) = i ∧ Even i := by
    intro l t H
    rcases H with H | H | ⟨i, H⟩
    · exact .inl (int_sub_int l H)
    · refine .inr fun j hj ⟨s, hs⟩ => absurd ⟨s, ?_⟩ H
      rw [hj, hs]
      push_cast
      ring
    · refine .inr fun j hj hj' => ⟨2 * i - j * l, ?_, (even_two_mul i).sub (hj'.mul_right l)⟩
      rw [hj] at H ⊢
      push_cast
      linear_combination 2 * H
  have O : ∀ l : ℤ, (∃ i : ℤ, p + -1 * l = i) ∨ ∀ i j : ℤ, m = i → n = j → Odd i → Odd j →
      (∃ s : ℤ, m * (p + -1 * l) = s) ∧ ∃ t : ℤ, n * (p + -1 * l) = t := by
    intro l
    by_cases hp : ∃ i : ℤ, p = i
    · exact .inl (int_sub_int l hp)
    refine .inr fun i j hi hj ⟨a, ha⟩ ⟨b, hb⟩ => ?_
    have hm' : ∃ i : ℤ, (m + 1) * 2⁻¹ = i := ⟨a + 1, by rw [hi, ha]; push_cast; ring⟩
    have hn' : ∃ i : ℤ, (n + 1) * 2⁻¹ = i := ⟨b + 1, by rw [hj, hb]; push_cast; ring⟩
    obtain ⟨s, hs⟩ := ((o₁.resolve_left hp).resolve_left (not_not.2 hm')).resolve_left
      (not_not.2 hn')
    obtain ⟨t, ht⟩ := ((o₂.resolve_left hp).resolve_left (not_not.2 hm')).resolve_left
      (not_not.2 hn')
    refine ⟨⟨s - i * l, ?_⟩, t - j * l, ?_⟩
    · push_cast
      rw [← hs, ← hi]
      ring
    · push_cast
      rw [← ht, ← hj]
      ring
  have z : p + -1 * ((0 : ℤ) : ℝ) = p := by simp
  have e₀ := h₁.product_pow h₂ (h.sub_int 0) (E 0 hm) (E 0 hn) (O 0)
  rw [z] at e₀
  obtain ⟨d₁, d₂, e⟩ := e₀
  obtain ⟨d₃, d₄, e'⟩ := h₁.product_pow h₂ (h.sub_int k) (E k hm) (E k hn) (O k)
  refine ⟨⟨d₁, d₂⟩, ⟨d₃, d₄⟩, ?_, e.symm⟩
  rw [e', mul_inv_cancel₀ (mul_ne_zero d₃.pow_ne d₄.pow_ne)]

theorem neg_one_even {j : ℤ} (h : p = j) (hj : Even j) : (-1 : ℝ) ^ p = 1 := by
  rw [h, Real.rpow_intCast, hj.neg_one_zpow]

theorem neg_one_odd {j : ℤ} (h : p = j) (hj : Odd j) : (-1 : ℝ) ^ p = -1 := by
  rw [h, Real.rpow_intCast, hj.neg_one_zpow]

end RealPowerIsDefined

/-! ### The powers of the interpretation -/

theorem realWithHeads_pow (E : HeadInterpretation ℝ) (u p : ℝ) : (PowerExtension.realWithHeads E).pow u p = u ^ p := rfl

theorem pow_defined_iff_real (E : HeadInterpretation ℝ) (u p : ℝ) :
    (PowerExtension.realWithHeads E).powDefined u p ↔ RealPowerIsDefined u p := Iff.rfl

theorem realWithHeads_lt (E : HeadInterpretation ℝ) (u v : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).lt u v ↔ u < v := Iff.rfl

/-- Real functions that have a value everywhere. -/
noncomputable def realFunctionsOfHeads (f : String → ℝ → ℝ) : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fn := fun s xs => f s (xs.headD 0), fnDefined := fun _ _ => True }

theorem withHeadInterpretation_realFunctionsOfHeads_fn_apply (f : String → ℝ → ℝ) (s : String) (x : ℝ) (xs : List ℝ) :
    (FieldInterpretation.real.withHeadInterpretation (realFunctionsOfHeads f)).ext.fn s (x :: xs) = f s x := rfl

theorem realFunctionsOfHeads_fn_defined (f : String → ℝ → ℝ) (s : String) (xs : List ℝ) :
    (FieldInterpretation.real.withHeadInterpretation (realFunctionsOfHeads f)).ext.fnDefined s xs ↔ True := Iff.rfl

end OSR.Toolkit
