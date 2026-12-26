module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.RootsOfMonomials
import OSR.Toolkit.SubstitutionDomain

/-!
# The substitution `y = x/(a + b x^n)^(1/n)` for every exponent `n`

With `s = p + (m + 1)/n` RUBI writes `∫ x^m (a + b x^n)^p dx = a^s ∫ y^m (1 - b y^n)^(-s - 1) dy`. `OSR.Toolkit.QuotientByRoot` has this for integers `n`.

* `IsQuotientByRootAt`: what `y` needs at a point. `isQuotientByRootAt_real`: over ℝ it has that where `a + b x^n > 0`.
  `isQuotientByRootAt_complex`: over ℂ it has that off the negative real axis for `a > 0`, `b ≥ 0` and a real `n` from -1 to 1;
* `arg_binomial_mem_of_nonneg`: then the argument of `a + b x^n` lies between `0` and `n arg x`;
* `InterpretationLaws.quotient_by_root_substitution` and `InterpretationLaws.monomial_quotient_by_root_substitution`: the rule without and with the factor `x^m`;
* `IsQuotientByRootPairAt`, `isQuotientByRootPairAt_real` and `InterpretationLaws.monomial_quotient_by_root_pair_substitution`: the same for
  `x^m (a₁ + b₁ x^n)^p (a₂ + b₂ x^n)^p` with `a₂ b₁ + a₁ b₂ = 0`, where the product of the bases is `a₁ a₂ + b₁ b₂ x^(2 n)`;
* `exists_pos_of_real_binomial_pos` and `exists_pos_of_two_real_binomials_pos`: over ℝ the cuts leave a point;
* `not_substitution_of_negative_base` and `not_substitution_of_negative_base_pair`: over ℂ the rules fail where the base lies on the cut.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- What `y = v/w^(1/n)` with `w = a + b v^n` needs at `x = v`: powers with the exponents `n` and `m` split, and `(a/w)^s w^s = a^s`. -/
structure IsQuotientByRootAt (P : PowerExtension I) (a b n m p s v : 𝕜) : Prop where
  root : P.powDefined (a + b * P.pow v n) n⁻¹
  root_m : P.powDefined (a + b * P.pow v n) (m * n⁻¹)
  pow_n : P.powDefined (v * (P.pow (a + b * P.pow v n) n⁻¹)⁻¹) n ∧ P.pow (v * (P.pow (a + b * P.pow v n) n⁻¹)⁻¹) n = P.pow v n * (a + b * P.pow v n)⁻¹
  pow_m : P.powDefined (v * (P.pow (a + b * P.pow v n) n⁻¹)⁻¹) m ∧
    P.pow (v * (P.pow (a + b * P.pow v n) n⁻¹)⁻¹) m = P.pow v m * (P.pow (a + b * P.pow v n) (m * n⁻¹))⁻¹
  ratio : P.powDefined (a * (a + b * P.pow v n)⁻¹) s
  coeff : P.powDefined a s
  shifted : P.powDefined (a + b * P.pow v n) s
  split : P.pow (a * (a + b * P.pow v n)⁻¹) s * P.pow (a + b * P.pow v n) s = P.pow a s

/-- `y' = a/(w^(1/n) w)` for `y = x/w^(1/n)`, `w = a + b x^n`. -/
theorem InterpretationLaws.hasStrictDerivAt_quotient_by_root (L : InterpretationLaws I P) {a b n v : 𝕜} (n0 : n ≠ 0) (h1 : P.powDefined v n)
    (h2 : P.powDefined (a + b * P.pow v n) n⁻¹) :
    HasStrictDerivAt (fun x => x * (P.pow (a + b * P.pow x n) n⁻¹)⁻¹) (a * (P.pow (a + b * P.pow v n) n⁻¹)⁻¹ * (a + b * P.pow v n)⁻¹) v := by
  have v0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ h2
  have R0 := L.alg.ne_zero _ _ h2
  have hx := hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) h1
  have hw := hasStrictDerivAt_powerExtension_comp L.pow ((hx.const_mul b).const_add a) h2
  refine ((hasStrictDerivAt_id v).fun_mul ((hasStrictDerivAt_inv R0).comp v hw)).congr_deriv ?_
  simp only [id, Function.comp]
  generalize hX : P.pow v n = X at w0 R0 ⊢
  generalize hR : P.pow (a + b * X) n⁻¹ = R at R0 ⊢
  generalize hW : a + b * X = W at w0 ⊢
  have e : a = W - b * X := by rw [← hW]; ring
  rw [e]
  field_simp
  ring

/-- The integrands agree: `v^m w^p = a^s y^m (1 - b y^n)^(-s - 1) y'` for `s = p + (m + 1)/n`. -/
theorem InterpretationLaws.quotient_by_root_integrand (L : InterpretationLaws I P) {a b n m p s v : 𝕜} (hs : s = p + (m + 1) * n⁻¹)
    (hp : P.powDefined (a + b * P.pow v n) p) (h : IsQuotientByRootAt P a b n m p s v) :
    a ≠ 0 ∧ P.powDefined (1 + -1 * b * P.pow (v * (P.pow (a + b * P.pow v n) n⁻¹)⁻¹) n) (s + 1) ∧
      P.pow (1 + -1 * b * P.pow (v * (P.pow (a + b * P.pow v n) n⁻¹)⁻¹) n) (s + 1) ≠ 0 ∧
      P.pow v m * P.pow (a + b * P.pow v n) p = P.pow a s * (P.pow (v * (P.pow (a + b * P.pow v n) n⁻¹)⁻¹) m *
        (P.pow (1 + -1 * b * P.pow (v * (P.pow (a + b * P.pow v n) n⁻¹)⁻¹) n) (s + 1))⁻¹ *
          (a * (P.pow (a + b * P.pow v n) n⁻¹)⁻¹ * (a + b * P.pow v n)⁻¹)) := by
  obtain ⟨h1, h2, ⟨-, h3⟩, ⟨-, h4⟩, h5, h6, h7, h8⟩ := h
  have a0 := L.pow.ne_zero _ _ h6
  have w0 := L.pow.ne_zero _ _ hp
  have e1 : 1 + -1 * b * (P.pow v n * (a + b * P.pow v n)⁻¹) = a * (a + b * P.pow v n)⁻¹ := by
    generalize P.pow v n = X at w0 ⊢
    field_simp
    ring
  have q0 : a * (a + b * P.pow v n)⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero w0)
  have h9 : P.powDefined (a * (a + b * P.pow v n)⁻¹) (s + 1) := L.pow.defined_of_eq_add_int 1 h5 (by push_cast; ring)
  have h10 : P.pow (a * (a + b * P.pow v n)⁻¹) (s + 1) = P.pow (a * (a + b * P.pow v n)⁻¹) s * (a * (a + b * P.pow v n)⁻¹) := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := s) 1 q0 (by push_cast; ring), zpow_one]
  have h11 : P.pow (a + b * P.pow v n) s = P.pow (a + b * P.pow v n) p * (P.pow (a + b * P.pow v n) (m * n⁻¹) * P.pow (a + b * P.pow v n) n⁻¹) := by
    rw [← (L.alg.add _ _ _ h2 h1).2, ← (L.alg.add _ _ _ hp (L.alg.add _ _ _ h2 h1).1).2, hs]
    congr 1; ring
  rw [h3, e1, h4]
  refine ⟨a0, h9, L.alg.ne_zero _ _ h9, ?_⟩
  rw [h10, ← h8, h11]
  have k1 := L.alg.ne_zero _ _ h1
  have k2 := L.alg.ne_zero _ _ h2
  have k3 := L.alg.ne_zero _ _ h5
  generalize P.pow (a * (a + b * P.pow v n)⁻¹) s = A at k3 ⊢
  generalize P.pow (a + b * P.pow v n) n⁻¹ = R at k1 ⊢
  generalize P.pow (a + b * P.pow v n) (m * n⁻¹) = M at k2 ⊢
  generalize P.pow (a + b * P.pow v n) p = F
  generalize a + b * P.pow v n = W at w0 ⊢
  field_simp

/-- Over ℝ, for `w = a + b x^n > 0`: `x > 0`, or `n` and `m` are integers; and `a > 0`, or `s` is an integer. -/
theorem isQuotientByRootAt_real {E : HeadInterpretation ℝ} {a b n m p s v : ℝ} (n0 : n ≠ 0) (hn : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, n = k)
    (hm : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, m = k) (hw : 0 < a + b * v ^ n) (ha : 0 < a ∨ a ≠ 0 ∧ ∃ k : ℤ, s = k) :
    IsQuotientByRootAt (PowerExtension.realWithHeads E) a b n m p s v := by
  have hR : 0 < (a + b * v ^ n) ^ n⁻¹ := Real.rpow_pos_of_pos hw _
  have key : ∀ r : ℝ, (0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, r = k) →
      (0 < v * ((a + b * v ^ n) ^ n⁻¹)⁻¹ ∨ v * ((a + b * v ^ n) ^ n⁻¹)⁻¹ ≠ 0 ∧ ∃ k : ℤ, r = k) ∧
        (v * ((a + b * v ^ n) ^ n⁻¹)⁻¹) ^ r = v ^ r * ((a + b * v ^ n) ^ (r * n⁻¹))⁻¹ := fun r hr => by
    refine ⟨hr.imp (fun h => mul_pos h (inv_pos.2 hR)) fun h => ⟨mul_ne_zero h.1 (inv_ne_zero hR.ne'), h.2⟩, ?_⟩
    rcases hr with hv | ⟨hv, k, rfl⟩
    · rw [Real.mul_rpow hv.le (inv_pos.2 hR).le, Real.inv_rpow hR.le, ← Real.rpow_mul hw.le, mul_comm n⁻¹]
    · rw [mul_comm (k : ℝ), Real.rpow_mul hw.le]
      simp only [Real.rpow_intCast]
      rw [mul_zpow, inv_zpow]
  have hq : 0 < a * (a + b * v ^ n)⁻¹ ∨ a * (a + b * v ^ n)⁻¹ ≠ 0 ∧ ∃ k : ℤ, s = k :=
    ha.imp (fun h => mul_pos h (inv_pos.2 hw)) fun h => ⟨mul_ne_zero h.1 (inv_ne_zero hw.ne'), h.2⟩
  refine ⟨.inl hw, .inl hw, ⟨(key n hn).1, (key n hn).2.trans ?_⟩, key m hm, hq, ha, .inl hw, ?_⟩
  · rw [mul_inv_cancel₀ n0, Real.rpow_one]; rfl
  · change (a * (a + b * v ^ n)⁻¹) ^ s * (a + b * v ^ n) ^ s = a ^ s
    rcases ha with h | ⟨h, k, rfl⟩
    · rw [← Real.mul_rpow (mul_pos h (inv_pos.2 hw)).le hw.le, inv_mul_cancel_right₀ hw.ne']
    · simp only [Real.rpow_intCast]
      rw [← mul_zpow, inv_mul_cancel_right₀ hw.ne']

/-- Over both fields, for `n = 1` or `n = -1` and integers `m` and `s`, every power is an integer power. -/
theorem InterpretationLaws.isQuotientByRootAt_of_integers (L : InterpretationLaws I P) {a b n m p s v : 𝕜} (hn : n = 1 ∨ n = -1) (hm : ∃ j : ℤ, m = j)
    (hs : ∃ i : ℤ, s = i) (v0 : v ≠ 0) (w0 : a + b * P.pow v n ≠ 0) (a0 : a ≠ 0) : IsQuotientByRootAt P a b n m p s v := by
  obtain ⟨j, rfl⟩ := hm
  obtain ⟨i, rfl⟩ := hs
  obtain ⟨z, rfl, hz⟩ : ∃ z : ℤ, n = z ∧ (z : 𝕜)⁻¹ = z ∧ z * z = 1 := by
    rcases hn with rfl | rfl
    exacts [⟨1, by simp⟩, ⟨-1, by norm_num⟩]
  have e : (j : 𝕜) * (z : 𝕜)⁻¹ = ((j * z : ℤ) : 𝕜) := by rw [hz.1]; push_cast; rfl
  have y0 : v * (P.pow (a + b * P.pow v z) (z : 𝕜)⁻¹)⁻¹ ≠ 0 := by
    rw [hz.1, L.pow.pow_int]; exact mul_ne_zero v0 (inv_ne_zero (zpow_ne_zero _ w0))
  refine ⟨?_, ?_, ⟨L.pow.int_defined _ _ y0, ?_⟩, ⟨L.pow.int_defined _ _ y0, ?_⟩, L.pow.int_defined _ _ (mul_ne_zero a0 (inv_ne_zero w0)),
    L.pow.int_defined _ _ a0, L.pow.int_defined _ _ w0, ?_⟩
  · rw [hz.1]; exact L.pow.int_defined _ _ w0
  · rw [e]; exact L.pow.int_defined _ _ w0
  · rw [hz.1]
    generalize a + b * P.pow v z = w at w0 ⊢
    simp only [L.pow.pow_int]
    rw [mul_zpow, inv_zpow, ← zpow_mul, hz.2, zpow_one]
  · rw [e, hz.1]
    generalize a + b * P.pow v z = w at w0 ⊢
    simp only [L.pow.pow_int]
    rw [mul_zpow, inv_zpow, ← zpow_mul, mul_comm z j]
  · generalize a + b * P.pow v z = w at w0 ⊢
    simp only [L.pow.pow_int]
    rw [← mul_zpow, inv_mul_cancel_right₀ w0]

/-- Over ℝ, for `a > 0` or `b > 0` and `n ≠ 0`, the base `a + b x^n` is positive near a point `x > 0`. -/
theorem exists_pos_of_real_binomial_pos {a b n : ℝ} (n0 : n ≠ 0) (hab : 0 < a ∨ 0 < b) : ∃ s : ℝ, 0 < s ∧ ∀ᶠ v in 𝓝 s, 0 < v ∧ 0 < a + b * v ^ n := by
  obtain ⟨z, hz, h⟩ : ∃ z : ℝ, 0 < z ∧ 0 < a + b * z := by
    rcases hab with h | h
    · refine ⟨a / (2 * (|b| + 1)), by positivity, ?_⟩
      have h1 : |b| * (a / (2 * (|b| + 1))) < a := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg b]
      have h2 : -|b| * (a / (2 * (|b| + 1))) ≤ b * (a / (2 * (|b| + 1))) := mul_le_mul_of_nonneg_right (neg_abs_le b) (by positivity)
      linarith
    · refine ⟨(|a| + 1) / b, by positivity, ?_⟩
      rw [mul_div_cancel₀ _ h.ne']
      linarith [neg_abs_le a]
  have hs : 0 < z ^ n⁻¹ := Real.rpow_pos_of_pos hz _
  have k : ContinuousAt (fun v : ℝ => a + b * v ^ n) (z ^ n⁻¹) := continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inl hs.ne')))
  refine ⟨_, hs, (lt_mem_nhds hs).and (k.eventually (lt_mem_nhds ?_))⟩
  change 0 < a + b * (z ^ n⁻¹) ^ n
  rwa [Real.rpow_inv_rpow hz.le n0]

/-- Over ℂ, for a real `n` from -1 to 1 other than 0, `a > 0` and `b ≥ 0`: the argument of `w = a + b x^n` lies between `0` and `n arg x`. -/
theorem arg_binomial_mem_of_nonneg {a b v : ℂ} {ν : ℝ} (hv : v ∈ Complex.slitPlane) (h1 : -1 ≤ ν) (h2 : ν ≤ 1) (ha : 0 < a.re ∧ a.im = 0) (hb : 0 ≤ b.re ∧ b.im = 0) :
    a + b * v ^ (ν : ℂ) ≠ 0 ∧ min 0 (ν * v.arg) ≤ (a + b * v ^ (ν : ℂ)).arg ∧ (a + b * v ^ (ν : ℂ)).arg ≤ max 0 (ν * v.arg) := by
  have v0 := Complex.slitPlane_ne_zero hv
  have hπ := Complex.mem_slitPlane_iff_arg.1 hv
  obtain ⟨u, D, hu, u0, hD0, hD1, e1, e2⟩ : ∃ (u : ℂ) (D : ℝ), u ∈ Complex.slitPlane ∧ u ≠ 0 ∧ 0 ≤ D ∧ D ≤ 1 ∧ v ^ (ν : ℂ) = u ^ (D : ℂ) ∧ ν * v.arg = D * u.arg := by
    rcases le_total 0 ν with h | h
    · exact ⟨v, ν, hv, v0, h, h2, rfl, rfl⟩
    · have ha : v⁻¹.arg = -v.arg := by rw [Complex.arg_inv, ite_eq_right hπ.1]
      refine ⟨v⁻¹, -ν, ?_, inv_ne_zero v0, by linarith, by linarith, ?_, by rw [ha]; ring⟩
      · rw [Complex.mem_slitPlane_iff_arg, ha]
        exact ⟨fun h3 => absurd (Complex.neg_pi_lt_arg v) (by linarith), inv_ne_zero v0⟩
      · rw [Complex.ofReal_neg, Complex.inv_cpow _ _ hπ.1, Complex.cpow_neg, inv_inv]
  have hS := (isInSector_const (x := u) D ⟨ha.1.le, ha.2⟩).add (sector_width_lt hu hD0 hD1) (isInSector_term (s := (D : ℂ)) u0 hb rfl hD0 le_rfl)
  have hlt : |D * u.arg| < Real.pi := by
    have h5 : |u.arg| < Real.pi := lt_of_le_of_ne (Complex.abs_arg_le_pi u) fun h => by
      rcases (abs_eq Real.pi_pos.le).1 h with h | h
      · exact Complex.slitPlane_arg_ne_pi hu h
      · exact (Complex.neg_pi_lt_arg u).ne' h
    rw [abs_mul, abs_of_nonneg hD0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hD1) h5
  have h3 := abs_lt.1 hlt
  have w0 : a + b * u ^ (D : ℂ) ≠ 0 := fun h => by
    have ea : a = (a.re : ℂ) := Complex.ext (by simp) (by simp [ha.2])
    have eb : b = (b.re : ℂ) := Complex.ext (by simp) (by simp [hb.2])
    have eu : u ^ (D : ℂ) = ((‖u‖ ^ D : ℝ) : ℂ) * Complex.exp ((D * u.arg : ℝ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero u0, Complex.log, add_mul, Complex.exp_add, Real.rpow_def_of_pos (norm_pos_iff.2 u0)]
      push_cast
      congr 2; ring
    have r0 : 0 < ‖u‖ ^ D := Real.rpow_pos_of_pos (norm_pos_iff.2 u0) D
    rw [eu, ea, eb, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    generalize D * u.arg = θ at h h3
    generalize ‖u‖ ^ D = r at h r0
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    rcases him with hb0 | h6 | h6
    · rw [hb0] at hre; linarith [ha.1]
    · exact r0.ne' h6
    · rw [← Complex.ofReal_sin, Complex.ofReal_re] at h6
      rw [(Real.sin_eq_zero_iff_of_lt_of_lt h3.1 h3.2).1 h6, Complex.ofReal_zero, Complex.cos_zero, Complex.one_re, mul_one] at hre
      nlinarith [ha.1, mul_nonneg hb.1 r0.le]
  rw [e1, e2]
  have h4 := hS.arg_mem w0 (lt_min (by linarith [Real.pi_pos]) h3.1) (max_lt Real.pi_pos h3.2)
  exact ⟨w0, h4⟩

/-- Over ℂ, for a real `n` from -1 to 1 other than 0, `a > 0`, `b ≥ 0` and `x` off the cut, every power splits. -/
theorem isQuotientByRootAt_complex {E : HeadInterpretation ℂ} {a b n m p s v : ℂ} {ν : ℝ} (hn : n = ν) (n0 : n ≠ 0) (hv : v ∈ Complex.slitPlane)
    (h1 : -1 ≤ ν) (h2 : ν ≤ 1) (ha : 0 < a.re ∧ a.im = 0) (hb : 0 ≤ b.re ∧ b.im = 0) :
    a + b * v ^ n ∈ Complex.slitPlane ∧ IsQuotientByRootAt (PowerExtension.complexWithHeads E) a b n m p s v := by
  subst hn
  have ν0 : ν ≠ 0 := fun h => n0 (by rw [h]; rfl)
  have hπ := Real.pi_pos
  have v0 := Complex.slitPlane_ne_zero hv
  have a0 : a ≠ 0 := fun h => by rw [h] at ha; exact lt_irrefl _ ha.1
  have hθ : -Real.pi < v.arg ∧ v.arg < Real.pi :=
    ⟨Complex.neg_pi_lt_arg v, lt_of_le_of_ne (Complex.arg_le_pi v) (Complex.slitPlane_arg_ne_pi hv)⟩
  obtain ⟨w0, h3, h4⟩ := arg_binomial_mem_of_nonneg hv h1 h2 ha hb
  generalize hw : a + b * v ^ (ν : ℂ) = w at w0 h3 h4
  generalize hθ' : v.arg = θ at hθ h3 h4
  generalize hω' : w.arg = ω at h3 h4
  -- `arg w = t arg (v^n)` with `0 ≤ t ≤ 1`, so `arg w / n = t arg v`
  obtain ⟨t, t0, t1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ω = t * (ν * θ) := by
    rcases lt_trichotomy (ν * θ) 0 with h | h | h
    · rw [min_eq_right h.le] at h3; rw [max_eq_left h.le] at h4
      exact ⟨ω / (ν * θ), div_nonneg_of_nonpos h4 h.le, (div_le_one_of_neg h).2 h3, (div_mul_cancel₀ _ h.ne).symm⟩
    · rw [h] at h3 h4 ⊢
      exact ⟨0, le_rfl, zero_le_one, by simp at h3 h4; linarith⟩
    · rw [min_eq_left h.le] at h3; rw [max_eq_right h.le] at h4
      exact ⟨ω / (ν * θ), div_nonneg h3 h.le, (div_le_one h).2 h4, (div_mul_cancel₀ _ h.ne').symm⟩
  have hωπ : -Real.pi < ω ∧ ω < Real.pi := by
    have h5 : |t * ν * θ| < Real.pi := by
      rw [abs_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ?_) (abs_lt.2 hθ)
      rw [abs_mul, abs_of_nonneg t0]
      exact mul_le_one₀ t1 (abs_nonneg _) (abs_le.2 ⟨h1, h2⟩)
    rw [ht, ← mul_assoc]; exact abs_lt.1 h5
  have hwS : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.2 ⟨by rw [hω']; exact hωπ.2.ne, w0⟩
  have hquot : ω * ν⁻¹ = t * θ := by rw [ht]; field_simp
  have htθ : -Real.pi < t * θ ∧ t * θ < Real.pi := by
    refine abs_lt.1 ?_
    rw [abs_mul, abs_of_nonneg t0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) t1) (abs_lt.2 hθ)
  have htθ' : -Real.pi < θ - t * θ ∧ θ - t * θ < Real.pi := by
    have e : θ - t * θ = (1 - t) * θ := by ring
    rw [e]
    refine abs_lt.1 ?_
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (by linarith)) (abs_lt.2 hθ)
  have him : (Complex.log w * (ν : ℂ)⁻¹).im = t * θ := by
    rw [← Complex.ofReal_inv, Complex.im_mul_ofReal, Complex.log_im, hω', hquot]
  have hR : Complex.log (w ^ (ν : ℂ)⁻¹) = Complex.log w * (ν : ℂ)⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero w0, Complex.log_exp (by rw [him]; exact htθ.1) (by rw [him]; exact htθ.2.le)]
  have R0 : w ^ (ν : ℂ)⁻¹ ≠ 0 := by simp [Complex.cpow_eq_zero_iff, w0]
  have y0 : v * (w ^ (ν : ℂ)⁻¹)⁻¹ ≠ 0 := mul_ne_zero v0 (inv_ne_zero R0)
  have hyim : (Complex.log v - Complex.log w * (ν : ℂ)⁻¹).im = θ - t * θ := by rw [Complex.sub_im, him, Complex.log_im, hθ']
  have hylog : Complex.log (v * (w ^ (ν : ℂ)⁻¹)⁻¹) = Complex.log v - Complex.log w * (ν : ℂ)⁻¹ := by
    rw [← Complex.log_exp (x := Complex.log v - Complex.log w * (ν : ℂ)⁻¹) (by rw [hyim]; exact htθ'.1) (by rw [hyim]; exact htθ'.2.le),
      Complex.exp_sub, Complex.exp_log v0, ← hR, Complex.exp_log R0, div_eq_mul_inv]
  have hyS : v * (w ^ (ν : ℂ)⁻¹)⁻¹ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.2 ⟨by rw [← Complex.log_im, hylog, hyim]; exact htθ'.2.ne, y0⟩
  have key : ∀ r : ℂ, (v * (w ^ (ν : ℂ)⁻¹)⁻¹) ^ r = v ^ r * (w ^ (r * (ν : ℂ)⁻¹))⁻¹ := fun r => by
    rw [Complex.cpow_def_of_ne_zero y0, hylog, Complex.cpow_def_of_ne_zero v0, Complex.cpow_def_of_ne_zero w0, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; ring
  have haS : a ∈ Complex.slitPlane := .inl ha.1
  have halog : (Complex.log a).im = 0 := by
    rw [Complex.log_im, Complex.arg_eq_zero_iff.2 ⟨ha.1.le, ha.2⟩]
  have q0 : a * w⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero w0)
  have hqim : (Complex.log a - Complex.log w).im = -ω := by rw [Complex.sub_im, halog, Complex.log_im, hω', zero_sub]
  have hqlog : Complex.log (a * w⁻¹) = Complex.log a - Complex.log w := by
    rw [← Complex.log_exp (x := Complex.log a - Complex.log w) (by rw [hqim]; linarith [hωπ.2]) (by rw [hqim]; linarith [hωπ.1]),
      Complex.exp_sub, Complex.exp_log a0, Complex.exp_log w0, div_eq_mul_inv]
  have hqS : a * w⁻¹ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.2 ⟨by rw [← Complex.log_im, hqlog, hqim]; linarith [hωπ.1], q0⟩
  refine ⟨hw ▸ hwS, ?_⟩
  constructor
  · exact .inl (hw ▸ hwS)
  · exact .inl (hw ▸ hwS)
  · change (v * ((a + b * v ^ (ν : ℂ)) ^ (ν : ℂ)⁻¹)⁻¹ ∈ Complex.slitPlane ∨ _) ∧ (v * ((a + b * v ^ (ν : ℂ)) ^ (ν : ℂ)⁻¹)⁻¹) ^ (ν : ℂ) = v ^ (ν : ℂ) * (a + b * v ^ (ν : ℂ))⁻¹
    rw [hw]
    exact ⟨.inl hyS, by rw [key, mul_inv_cancel₀ n0, Complex.cpow_one]⟩
  · change (v * ((a + b * v ^ (ν : ℂ)) ^ (ν : ℂ)⁻¹)⁻¹ ∈ Complex.slitPlane ∨ _) ∧ (v * ((a + b * v ^ (ν : ℂ)) ^ (ν : ℂ)⁻¹)⁻¹) ^ m = v ^ m * ((a + b * v ^ (ν : ℂ)) ^ (m * (ν : ℂ)⁻¹))⁻¹
    rw [hw]
    exact ⟨.inl hyS, key m⟩
  · exact .inl (by change a * (a + b * v ^ (ν : ℂ))⁻¹ ∈ _; rw [hw]; exact hqS)
  · exact .inl haS
  · exact .inl (hw ▸ hwS)
  · change (a * (a + b * v ^ (ν : ℂ))⁻¹) ^ s * (a + b * v ^ (ν : ℂ)) ^ s = a ^ s
    rw [hw, Complex.cpow_def_of_ne_zero q0, hqlog, Complex.cpow_def_of_ne_zero w0, Complex.cpow_def_of_ne_zero a0, ← Complex.exp_add]
    congr 1; ring

/-- Over ℝ, for `a > 0`, `b ≥ 0` and `-1 ≤ n ≤ 1`, no point is left out: for `x < 0` the exponent `n` is 1 or -1. -/
theorem isQuotientByRootAt_real_of_small_exponent {E : HeadInterpretation ℝ} {a b n m p s v : ℝ} (n0 : n ≠ 0) (ha : 0 < a) (hb : 0 < b ∨ b = 0)
    (h1 : -1 < n ∨ n = -1) (h2 : n < 1 ∨ 1 = n) (hn : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, n = k) (hm : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, m = k)
    (hp : 0 < a + b * v ^ n ∨ a + b * v ^ n ≠ 0 ∧ ∃ k : ℤ, p = k) (hs : s = p + (m + 1) * n⁻¹) :
    IsQuotientByRootAt (PowerExtension.realWithHeads E) a b n m p s v := by
  rcases hp with hw | ⟨w0, i, rfl⟩
  · exact isQuotientByRootAt_real n0 hn hm hw (.inl ha)
  rcases hn with hv | ⟨v0, k, rfl⟩
  · exact isQuotientByRootAt_real n0 (.inl hv) hm (add_pos_of_pos_of_nonneg ha (mul_nonneg (hb.elim le_of_lt ge_of_eq) (Real.rpow_nonneg hv.le _))) (.inl ha)
  rcases hm with hv | ⟨-, j, rfl⟩
  · exact isQuotientByRootAt_real n0 (.inl hv) (.inl hv) (add_pos_of_pos_of_nonneg ha (mul_nonneg (hb.elim le_of_lt ge_of_eq) (Real.rpow_nonneg hv.le _))) (.inl ha)
  have hk : k = 1 ∨ k = -1 := by
    have g1 : (-1 : ℤ) ≤ k := by exact_mod_cast h1.elim le_of_lt ge_of_eq
    have g2 : k ≤ 1 := by exact_mod_cast h2.elim le_of_lt ge_of_eq
    have g3 : k ≠ 0 := fun h => n0 (by rw [h]; simp)
    omega
  refine (InterpretationLaws.realWithHeads E).isQuotientByRootAt_of_integers (hk.imp (fun h => by rw [h]; simp) fun h => by rw [h]; simp) ⟨j, rfl⟩ ?_ v0 w0 ha.ne'
  rcases hk with rfl | rfl
  · exact ⟨i + (j + 1), by rw [hs]; push_cast; ring⟩
  · exact ⟨i - (j + 1), by rw [hs]; push_cast; ring⟩

/-- The conditions of the rules over ℂ in the form that `isQuotientByRootAt_complex` needs. -/
theorem isQuotientByRootAt_complex_of_conditions {E : HeadInterpretation ℂ} {a b n m p s v : ℂ} (n0 : n ≠ 0)
    (ha : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 a) (hb : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 b ∨ b = 0)
    (h1 : (FieldInterpretation.complex.withHeadInterpretation E).lt (-1) n ∨ n = -1)
    (h2 : (FieldInterpretation.complex.withHeadInterpretation E).lt n 1 ∨ 1 = n) (hv : v ∈ Complex.slitPlane) :
    IsQuotientByRootAt (PowerExtension.complexWithHeads E) a b n m p s v := by
  obtain ⟨ν, hn, h3, h4⟩ := exists_real_of_mem_Icc h1 h2
  refine (isQuotientByRootAt_complex hn n0 hv h3 h4 ⟨by simpa using ha.2.2, ha.2.1⟩ ?_).2
  rcases hb with h | rfl
  · exact ⟨by simpa using h.2.2.le, h.2.1⟩
  · simp

/-- `a + b x^n`. -/
def binomialInX : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))

/-- `y = x/(a + b x^n)^(1/n)`. -/
def quotientByRoot : Expr := .app2 .mul (.var "x") (.pow (.pow binomialInX (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.int (-1)))

/-- `(1 - b y^n)^(e + 1)` with `x` for `y`. -/
def oneSubPower (e : Expr) : Expr :=
  .pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .add e (.int 1))

/-- `p + 1/n`. -/
def exponentShift : Expr := .app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))

/-- `p + (m + 1)/n`. -/
def exponentShiftWithPower : Expr := .app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))

/-- **`∫ (a + b x^n)^p dx = a^s ∫ (1 - b y^n)^(-s - 1) dy`** for `y = x/(a + b x^n)^(1/n)` and `s = p + 1/n`, where `G` is a way to write `a^s`. -/
theorem InterpretationLaws.quotient_by_root_substitution (L : InterpretationLaws I P) {cs : List Condition} {F' G : Expr} (Q : (String → 𝕜) → Prop)
    (hG : (G.varList.all fun k => decide (k ≠ "I1")) = true)
    (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ (.pow binomialInX (.var "p")) ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ (.pow binomialInX (.var "p")))
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 ∧ ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") →
      P.powDefined (env "a" + env "b" * P.pow v (env "n")) (env "p") →
        IsQuotientByRootAt P (env "a") (env "b") (env "n") 0 (env "p") (env "p" + (env "n")⁻¹) v ∧
          TermIsDefined I P (Function.update env "x" v) G ∧ exprValue I P (Function.update env "x" v) G = P.pow (env "a") (env "p" + (env "n")⁻¹)) :
    SubstitutionHoldsForAllExponents I P "x" cs F' (.app2 .mul G (.var "I1"))
      [("I1", .app2 .mul (.int 1) (.pow (oneSubPower exponentShift) (.int (-1))))] [("I1", quotientByRoot)] := by
  refine L.substitution_holds_with_locally_constant_factor Q ⟨by decide, hG⟩ hF' hv fun env hc t hF => ?_
  obtain ⟨n0, hs⟩ := hs env hc
  simp only [binomialInX, quotientByRoot, oneSubPower, exponentShift] at hF ⊢
  read_rule at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at hF hs n0 ⊢
  simp only [one_mul]
  refine ⟨P.pow a (p + n⁻¹), fun v => a * (P.pow (a + b * P.pow v n) n⁻¹)⁻¹ * (a + b * P.pow v n)⁻¹, ?_⟩
  filter_upwards [hF] with v ⟨⟨h1, h2⟩, hq⟩
  obtain ⟨hR, hG1, hG2⟩ := hs v hq h1 h2
  obtain ⟨a0, k1, k2, k3⟩ := L.quotient_by_root_integrand (by rw [zero_add, one_mul]) h2 hR
  have R0 := L.alg.ne_zero _ _ hR.root
  have p0 : ∀ u : 𝕜, P.pow u 0 = 1 := fun u => by simpa using L.pow.pow_int u 0
  simp only [p0, one_mul] at k3
  exact ⟨⟨⟨⟨h1, n0, .inr hR.root⟩, R0⟩, L.hasStrictDerivAt_quotient_by_root n0 h1 hR.root,
    mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero (L.pow.ne_zero _ _ h2))⟩, ⟨hG1, hG2⟩, ⟨⟨hR.pow_n.1, n0, .inr k1⟩, k2⟩, k3⟩

/-- **`∫ x^m (a + b x^n)^p dx = a^s ∫ y^m (1 - b y^n)^(-s - 1) dy`** for `y = x/(a + b x^n)^(1/n)` and `s = p + (m + 1)/n`, where `G` is a way to write `a^s`. -/
theorem InterpretationLaws.monomial_quotient_by_root_substitution (L : InterpretationLaws I P) {cs : List Condition} {F' G : Expr} (Q : (String → 𝕜) → Prop)
    (hG : (G.varList.all fun k => decide (k ≠ "I1")) = true)
    (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ (.app2 .mul (.pow (.var "x") (.var "m")) (.pow binomialInX (.var "p"))) ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ (.app2 .mul (.pow (.var "x") (.var "m")) (.pow binomialInX (.var "p"))))
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 ∧ ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → P.powDefined v (env "m") →
      P.powDefined (env "a" + env "b" * P.pow v (env "n")) (env "p") →
        IsQuotientByRootAt P (env "a") (env "b") (env "n") (env "m") (env "p") (env "p" + (env "m" + 1) * (env "n")⁻¹) v ∧
          TermIsDefined I P (Function.update env "x" v) G ∧
            exprValue I P (Function.update env "x" v) G = P.pow (env "a") (env "p" + (env "m" + 1) * (env "n")⁻¹)) :
    SubstitutionHoldsForAllExponents I P "x" cs F' (.app2 .mul G (.var "I1"))
      [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.pow (oneSubPower exponentShiftWithPower) (.int (-1))))] [("I1", quotientByRoot)] := by
  refine L.substitution_holds_with_locally_constant_factor Q ⟨by decide, hG⟩ hF' hv fun env hc t hF => ?_
  obtain ⟨n0, hs⟩ := hs env hc
  simp only [binomialInX, quotientByRoot, oneSubPower, exponentShiftWithPower] at hF ⊢
  read_rule at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m, env "p" = p at hF hs n0 ⊢
  simp only [one_mul]
  refine ⟨P.pow a (p + (m + 1) * n⁻¹), fun v => a * (P.pow (a + b * P.pow v n) n⁻¹)⁻¹ * (a + b * P.pow v n)⁻¹, ?_⟩
  filter_upwards [hF] with v ⟨⟨h0, h1, h2⟩, hq⟩
  obtain ⟨hR, hG1, hG2⟩ := hs v hq h1 h0 h2
  obtain ⟨a0, k1, k2, k3⟩ := L.quotient_by_root_integrand (rfl) h2 hR
  have R0 := L.alg.ne_zero _ _ hR.root
  exact ⟨⟨⟨⟨h1, n0, .inr hR.root⟩, R0⟩, L.hasStrictDerivAt_quotient_by_root n0 h1 hR.root,
    mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero (L.pow.ne_zero _ _ h2))⟩, ⟨hG1, hG2⟩, ⟨hR.pow_m.1, ⟨hR.pow_n.1, n0, .inr k1⟩, k2⟩, k3⟩

/-- Over ℂ at `a = b = 1`, `n = 2`, `x = 2 i`: the base `1 + x^2` is `-3`, so `y = x/(1 + x^2)^(1/2)` has no value. A rule whose integrand has one is wrong. -/
theorem not_substitution_of_negative_base {E : HeadInterpretation ℂ} {cs : List Condition} {F G K : Expr} (env : String → ℂ)
    (henv : env "a" = 1 ∧ env "b" = 1 ∧ env "n" = 2 ∧ env "p" = 1)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c)
    (hF : ∀ v : ℂ, (PowerExtension.complexWithHeads E).powDefined v 1 → (PowerExtension.complexWithHeads E).powDefined v 2 →
      (PowerExtension.complexWithHeads E).powDefined (1 + (PowerExtension.complexWithHeads E).pow v 2) 1 → TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) F) :
    ¬SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F G [("I1", K)] [("I1", quotientByRoot)] := by
  have L := InterpretationLaws.complexWithHeads E
  obtain ⟨ha, hb, hn, -⟩ := henv
  have e : (1 : ℂ) + (2 * Complex.I) ^ 2 = -3 := by rw [mul_pow, Complex.I_sq]; norm_num
  refine not_substitutionHoldsForAllExponents_of_variable_undefined env (2 * Complex.I) hc ?_ fun h => ?_
  · have k : ContinuousAt (fun v : ℂ => 1 + v ^ 2) (2 * Complex.I) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (show 2 * Complex.I ≠ 0 by simp), k.eventually_ne (show (1 : ℂ) + (2 * Complex.I) ^ 2 ≠ 0 by rw [e]; norm_num)] with v h1 h2
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hF v (.inr ⟨h1, 1, by simp⟩) (.inr ⟨h1, 2, by simp⟩) (.inr ⟨?_, 1, by simp⟩))
    change (1 : ℂ) + v ^ (2 : ℂ) ≠ 0
    exact_mod_cast h2
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    simp only [quotientByRoot, binomialInX] at h
    read_rule at h
    simp only [ha, hb, hn, one_mul] at h
    have e2 : (1 : ℂ) + (PowerExtension.complexWithHeads E).pow (2 * Complex.I) 2 = -3 := by
      change (1 : ℂ) + (2 * Complex.I) ^ (2 : ℂ) = -3
      rw [← e]; norm_cast
    rw [e2] at h
    have h3 : ¬(PowerExtension.complexWithHeads E).powDefined (-3) (2 : ℂ)⁻¹ := fun h => by
      rcases h with h | ⟨-, k, hk⟩
      · rcases h with h | h <;> norm_num at h
      · exact two_inv_ne_int k hk
    exact h.1.2.2.elim (fun h => absurd h.1 (by decide)) h3

/-- Two binomials `w₁ = a₁ + b₁ x^n`, `w₂ = a₂ + b₂ x^n` whose powers are the powers of `w₁ w₂ = a₁ a₂ + b₁ b₂ x^(2 n)` at `x = v`. -/
structure IsQuotientByRootPairAt (P : PowerExtension I) (a₁ b₁ a₂ b₂ n m p s v : 𝕜) : Prop where
  quotient : IsQuotientByRootAt P (a₁ * a₂) (b₁ * b₂) (2 * n) m p s v
  double : P.powDefined v (2 * n)
  whole : P.powDefined (a₁ * a₂ + b₁ * b₂ * P.pow v (2 * n)) p
  root₁ : P.powDefined (a₁ + b₁ * P.pow v n) (2 * n)⁻¹
  root₂ : P.powDefined (a₂ + b₂ * P.pow v n) (2 * n)⁻¹
  roots : P.pow (a₁ + b₁ * P.pow v n) (2 * n)⁻¹ * P.pow (a₂ + b₂ * P.pow v n) (2 * n)⁻¹ = P.pow (a₁ * a₂ + b₁ * b₂ * P.pow v (2 * n)) (2 * n)⁻¹
  powers : P.pow (a₁ + b₁ * P.pow v n) p * P.pow (a₂ + b₂ * P.pow v n) p = P.pow (a₁ * a₂ + b₁ * b₂ * P.pow v (2 * n)) p

/-- `(a/w)^s w^s = a^s` over ℝ for `w > 0`, and `a > 0` or an integer `s`. -/
theorem div_rpow_mul_rpow_of_pos {a w s : ℝ} (hw : 0 < w) (ha : 0 < a ∨ a ≠ 0 ∧ ∃ k : ℤ, s = k) :
    (0 < a * w⁻¹ ∨ a * w⁻¹ ≠ 0 ∧ ∃ k : ℤ, s = k) ∧ (a * w⁻¹) ^ s * w ^ s = a ^ s := by
  refine ⟨ha.imp (fun h => mul_pos h (inv_pos.2 hw)) fun h => ⟨mul_ne_zero h.1 (inv_ne_zero hw.ne'), h.2⟩, ?_⟩
  rcases ha with h | ⟨h, k, rfl⟩
  · rw [← Real.mul_rpow (mul_pos h (inv_pos.2 hw)).le hw.le, inv_mul_cancel_right₀ hw.ne']
  · simp only [Real.rpow_intCast]
    rw [← mul_zpow, inv_mul_cancel_right₀ hw.ne']

/-- `a₁^s a₂^s = (a₁ a₂)^s` over ℝ for positive `a₁`, `a₂`, or an integer `s`. -/
theorem rpow_mul_rpow_of_pos_or_int {a₁ a₂ s : ℝ} (ha₁ : 0 < a₁ ∨ a₁ ≠ 0 ∧ ∃ k : ℤ, s = k) (ha₂ : 0 < a₂ ∨ a₂ ≠ 0 ∧ ∃ k : ℤ, s = k) : a₁ ^ s * a₂ ^ s = (a₁ * a₂) ^ s := by
  rcases ha₁ with h1 | ⟨-, k, rfl⟩
  · rcases ha₂ with h2 | ⟨-, k, rfl⟩
    · exact (Real.mul_rpow h1.le h2.le).symm
    · simp only [Real.rpow_intCast]; exact (mul_zpow _ _ _).symm
  · simp only [Real.rpow_intCast]; exact (mul_zpow _ _ _).symm

/-- Over ℝ, where both binomials are positive: `x > 0`, or `n` and `m` are integers; and `a₁, a₂ > 0`, or `s` is an integer. -/
theorem isQuotientByRootPairAt_real {E : HeadInterpretation ℝ} {a₁ b₁ a₂ b₂ n m p s v : ℝ} (h : a₂ * b₁ + a₁ * b₂ = 0) (n0 : n ≠ 0)
    (hn : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, n = k) (hm : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, m = k) (h1 : 0 < a₁ + b₁ * v ^ n) (h2 : 0 < a₂ + b₂ * v ^ n)
    (ha₁ : 0 < a₁ ∨ a₁ ≠ 0 ∧ ∃ k : ℤ, s = k) (ha₂ : 0 < a₂ ∨ a₂ ≠ 0 ∧ ∃ k : ℤ, s = k) :
    IsQuotientByRootPairAt (PowerExtension.realWithHeads E) a₁ b₁ a₂ b₂ n m p s v := by
  have hn2 : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, 2 * n = k := hn.imp_right fun h => ⟨h.1, h.2.elim fun k hk => ⟨2 * k, by rw [hk]; push_cast; rfl⟩⟩
  have e : v ^ (2 * n) = v ^ n * v ^ n := by
    rcases hn with hv | ⟨v0, k, rfl⟩
    · rw [two_mul, Real.rpow_add hv]
    · rw [show (2 : ℝ) * k = ((2 * k : ℤ) : ℝ) by push_cast; rfl]
      simp only [Real.rpow_intCast]
      rw [two_mul, zpow_add₀ v0]
  have hw : (a₁ + b₁ * v ^ n) * (a₂ + b₂ * v ^ n) = a₁ * a₂ + b₁ * b₂ * v ^ (2 * n) := by
    rw [e]; linear_combination v ^ n * h
  have hpos : 0 < a₁ * a₂ + b₁ * b₂ * v ^ (2 * n) := hw ▸ mul_pos h1 h2
  have ha : 0 < a₁ * a₂ ∨ a₁ * a₂ ≠ 0 ∧ ∃ k : ℤ, s = k := by
    rcases ha₁ with h3 | h3
    · exact ha₂.imp (mul_pos h3) fun h4 => ⟨mul_ne_zero h3.ne' h4.1, h4.2⟩
    · exact .inr ⟨mul_ne_zero h3.1 (ha₂.elim ne_of_gt (·.1)), h3.2⟩
  have key : ∀ r : ℝ, (a₁ + b₁ * v ^ n) ^ r * (a₂ + b₂ * v ^ n) ^ r = (a₁ * a₂ + b₁ * b₂ * v ^ (2 * n)) ^ r := fun r => by
    rw [← Real.mul_rpow h1.le h2.le, hw]
  exact ⟨isQuotientByRootAt_real (mul_ne_zero two_ne_zero n0) hn2 hm hpos ha, hn2, .inl hpos, .inl h1, .inl h2, key _, key _⟩

/-- Over ℝ, two binomials with `a₂ b₁ + a₁ b₂ = 0`, each with a positive coefficient, are positive together near a point `x > 0`. -/
theorem exists_pos_of_two_real_binomials_pos {a₁ b₁ a₂ b₂ n : ℝ} (h : a₂ * b₁ + a₁ * b₂ = 0) (n0 : n ≠ 0) (a₁0 : a₁ ≠ 0) (a₂0 : a₂ ≠ 0)
    (h1 : 0 < a₁ ∨ 0 < b₁) (h2 : 0 < a₂ ∨ 0 < b₂) : ∃ s : ℝ, 0 < s ∧ ∀ᶠ v in 𝓝 s, 0 < v ∧ 0 < a₁ + b₁ * v ^ n ∧ 0 < a₂ + b₂ * v ^ n := by
  obtain ⟨z, hz, h3, h4⟩ : ∃ z : ℝ, 0 < z ∧ 0 < a₁ + b₁ * z ∧ 0 < a₂ + b₂ * z := by
    have small : ∀ a b z : ℝ, 0 < a → 0 < z → z ≤ a / (2 * (|b| + 1)) → 0 < a + b * z := fun a b z ha hz h => by
      rw [le_div_iff₀ (by positivity)] at h
      have k1 := mul_le_mul_of_nonneg_right (neg_abs_le b) hz.le
      nlinarith [abs_nonneg b]
    have large : ∀ a b : ℝ, 0 < b → 0 < (|a| + 1) / b ∧ 0 < a + b * ((|a| + 1) / b) := fun a b hb => by
      refine ⟨by positivity, ?_⟩
      rw [mul_div_cancel₀ _ hb.ne']; linarith [neg_abs_le a]
    rcases lt_or_gt_of_ne a₁0 with k1 | k1 <;> rcases lt_or_gt_of_ne a₂0 with k2 | k2
    · have b1 := h1.resolve_left k1.le.not_gt
      have b2 := h2.resolve_left k2.le.not_gt
      nlinarith [mul_neg_of_neg_of_pos k2 b1, mul_neg_of_neg_of_pos k1 b2]
    · have b1 := h1.resolve_left k1.le.not_gt
      have b2 : 0 < b₂ := by
        by_contra h5
        nlinarith [mul_pos k2 b1, mul_nonneg_of_nonpos_of_nonpos k1.le (not_lt.1 h5)]
      obtain ⟨hz, h3⟩ := large a₁ b₁ b1
      exact ⟨_, hz, h3, add_pos k2 (mul_pos b2 hz)⟩
    · have b2 := h2.resolve_left k2.le.not_gt
      have b1 : 0 < b₁ := by
        by_contra h5
        nlinarith [mul_pos k1 b2, mul_nonneg_of_nonpos_of_nonpos k2.le (not_lt.1 h5)]
      obtain ⟨hz, h3⟩ := large a₂ b₂ b2
      exact ⟨_, hz, add_pos k1 (mul_pos b1 hz), h3⟩
    · have hz : 0 < min (a₁ / (2 * (|b₁| + 1))) (a₂ / (2 * (|b₂| + 1))) := lt_min (by positivity) (by positivity)
      exact ⟨_, hz, small _ _ _ k1 hz (min_le_left _ _), small _ _ _ k2 hz (min_le_right _ _)⟩
  have hs : 0 < z ^ n⁻¹ := Real.rpow_pos_of_pos hz _
  have k : ∀ a b : ℝ, 0 < a + b * z → ∀ᶠ v in 𝓝 (z ^ n⁻¹), 0 < a + b * v ^ n := fun a b hab => by
    have k : ContinuousAt (fun v : ℝ => a + b * v ^ n) (z ^ n⁻¹) := continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inl hs.ne')))
    refine k.eventually (lt_mem_nhds ?_)
    change 0 < a + b * (z ^ n⁻¹) ^ n
    rwa [Real.rpow_inv_rpow hz.le n0]
  exact ⟨_, hs, (lt_mem_nhds hs).and ((k _ _ h3).and (k _ _ h4))⟩

/-- `a₁ + b₁ x^n`. -/
def firstBinomialInX : Expr := .app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))

/-- `a₂ + b₂ x^n`. -/
def secondBinomialInX : Expr := .app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))

/-- `x^m (a₁ + b₁ x^n)^p (a₂ + b₂ x^n)^p`. -/
def monomialTimesTwoBinomialPowers : Expr :=
  .app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow firstBinomialInX (.var "p"))) (.pow secondBinomialInX (.var "p"))

/-- `1/(2 n)`. -/
def halfInverse : Expr := .app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))

/-- `y = x/((a₁ + b₁ x^n)^(1/(2 n)) (a₂ + b₂ x^n)^(1/(2 n)))`. -/
def quotientByRootPair : Expr :=
  .app2 .mul (.var "x") (.pow (.app2 .mul (.pow firstBinomialInX halfInverse) (.pow secondBinomialInX halfInverse)) (.int (-1)))

/-- `y^m (1 - b₁ b₂ y^(2 n))^(-s - 1)` for `s = p + (m + 1)/(2 n)`, with `x` for `y`. -/
def quotientByRootPairIntegrand : Expr :=
  .app2 .mul (.pow (.var "x") (.var "m")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))
    (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))) (.int 1))) (.int (-1)))

/-- **`∫ x^m (a₁ + b₁ x^n)^p (a₂ + b₂ x^n)^p dx = (a₁ a₂)^s ∫ y^m (1 - b₁ b₂ y^(2 n))^(-s - 1) dy`**, where `G` is a way to write `(a₁ a₂)^s`. -/
theorem InterpretationLaws.monomial_quotient_by_root_pair_substitution (L : InterpretationLaws I P) {cs : List Condition} {F' G : Expr} (Q : (String → 𝕜) → Prop)
    (hG : (G.varList.all fun k => decide (k ≠ "I1")) = true)
    (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ monomialTimesTwoBinomialPowers ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ monomialTimesTwoBinomialPowers)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 ∧ ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → P.powDefined v (env "m") →
      IsQuotientByRootPairAt P (env "a1") (env "b1") (env "a2") (env "b2") (env "n") (env "m") (env "p") (env "p" + (env "m" + 1) * (2 * env "n")⁻¹) v ∧
        TermIsDefined I P (Function.update env "x" v) G ∧
          exprValue I P (Function.update env "x" v) G = P.pow (env "a1" * env "a2") (env "p" + (env "m" + 1) * (2 * env "n")⁻¹)) :
    SubstitutionHoldsForAllExponents I P "x" cs F' (.app2 .mul G (.var "I1")) [("I1", quotientByRootPairIntegrand)] [("I1", quotientByRootPair)] := by
  refine L.substitution_holds_with_locally_constant_factor Q ⟨by decide, hG⟩ hF' hv fun env hc t hF => ?_
  obtain ⟨n0, hs⟩ := hs env hc
  simp only [monomialTimesTwoBinomialPowers, firstBinomialInX, secondBinomialInX, halfInverse, quotientByRootPair, quotientByRootPairIntegrand] at hF ⊢
  read_rule at hF ⊢
  generalize env "a1" = a₁, env "b1" = b₁, env "a2" = a₂, env "b2" = b₂, env "n" = n, env "m" = m, env "p" = p at hF hs n0 ⊢
  simp only [one_mul]
  have N0 : 2 * n ≠ 0 := mul_ne_zero two_ne_zero n0
  refine ⟨P.pow (a₁ * a₂) (p + (m + 1) * (2 * n)⁻¹), fun v => a₁ * a₂ * (P.pow (a₁ * a₂ + b₁ * b₂ * P.pow v (2 * n)) (2 * n)⁻¹)⁻¹ * (a₁ * a₂ + b₁ * b₂ * P.pow v (2 * n))⁻¹, ?_⟩
  filter_upwards [hF.eventually_nhds] with v hv
  have hy : (fun x => x * (P.pow (a₁ + b₁ * P.pow x n) (2 * n)⁻¹ * P.pow (a₂ + b₂ * P.pow x n) (2 * n)⁻¹)⁻¹) =ᶠ[𝓝 v]
      fun x => x * (P.pow (a₁ * a₂ + b₁ * b₂ * P.pow x (2 * n)) (2 * n)⁻¹)⁻¹ := hv.mono fun x hx => by
    dsimp only
    rw [(hs x hx.2 (by simp only [hx]) (by simp only [hx])).1.roots]
  obtain ⟨⟨⟨h0, h1, h2⟩, -, h3⟩, hq⟩ := hv.self_of_nhds
  obtain ⟨hR, hG1, hG2⟩ := hs v hq h1 h0
  have hd := (L.hasStrictDerivAt_quotient_by_root N0 hR.double hR.quotient.root).congr_of_eventuallyEq hy.symm
  obtain ⟨a0, k1, k2, k3⟩ := L.quotient_by_root_integrand rfl hR.whole hR.quotient
  have R0 := L.alg.ne_zero _ _ hR.quotient.root
  rw [← mul_assoc (-1) b₁ b₂] at k1 k2 k3
  rw [hR.roots, mul_assoc (P.pow v m), hR.powers]
  exact ⟨⟨⟨⟨⟨h1, N0, .inr hR.root₁⟩, h1, N0, .inr hR.root₂⟩, R0⟩, hd, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero (L.pow.ne_zero _ _ hR.whole))⟩,
    ⟨hG1, hG2⟩, ⟨hR.quotient.pow_m.1, ⟨.inr hR.quotient.pow_n.1, N0, .inr k1⟩, k2⟩, k3⟩

/-- Over ℂ at `a₁ = b₁ = a₂ = 1`, `b₂ = -1`, `n = 2`, `x = 2 i`: the base `1 + x^2` is `-3`, so its power `1/4` has no value, and neither has `y`. A rule whose integrand has one is wrong. -/
theorem not_substitution_of_negative_base_pair {E : HeadInterpretation ℂ} {cs : List Condition} {F G K : Expr} (env : String → ℂ)
    (henv : env "a1" = 1 ∧ env "b1" = 1 ∧ env "n" = 2)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c)
    (hF : ∀ v : ℂ, (PowerExtension.complexWithHeads E).powDefined v 1 → (PowerExtension.complexWithHeads E).powDefined v 2 →
      (PowerExtension.complexWithHeads E).powDefined (1 + (PowerExtension.complexWithHeads E).pow v 2) 1 →
      (PowerExtension.complexWithHeads E).powDefined (1 + -(PowerExtension.complexWithHeads E).pow v 2) 1 → TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) F) :
    ¬SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F G [("I1", K)] [("I1", quotientByRootPair)] := by
  have L := InterpretationLaws.complexWithHeads E
  obtain ⟨ha, hb, hn⟩ := henv
  have e0 : (2 * Complex.I) ^ 2 = -4 := by rw [mul_pow, Complex.I_sq]; norm_num
  have e : (1 : ℂ) + (2 * Complex.I) ^ 2 = -3 := by rw [e0]; norm_num
  refine not_substitutionHoldsForAllExponents_of_variable_undefined env (2 * Complex.I) hc ?_ fun h => ?_
  · have k1 : ContinuousAt (fun v : ℂ => 1 + v ^ 2) (2 * Complex.I) := by fun_prop
    have k2 : ContinuousAt (fun v : ℂ => 1 + -v ^ 2) (2 * Complex.I) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (show 2 * Complex.I ≠ 0 by simp), k1.eventually_ne (show (1 : ℂ) + (2 * Complex.I) ^ 2 ≠ 0 by rw [e]; norm_num),
      k2.eventually_ne (show (1 : ℂ) + -(2 * Complex.I) ^ 2 ≠ 0 by rw [e0]; norm_num)] with v h1 h2 h3
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hF v (.inr ⟨h1, 1, by simp⟩) (.inr ⟨h1, 2, by simp⟩) (.inr ⟨?_, 1, by simp⟩) (.inr ⟨?_, 1, by simp⟩))
    · change (1 : ℂ) + v ^ (2 : ℂ) ≠ 0
      exact_mod_cast h2
    · change (1 : ℂ) + -v ^ (2 : ℂ) ≠ 0
      exact_mod_cast h3
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    simp only [quotientByRootPair, firstBinomialInX, secondBinomialInX, halfInverse] at h
    read_rule at h
    simp only [ha, hb, hn, one_mul] at h
    have e2 : (1 : ℂ) + (PowerExtension.complexWithHeads E).pow (2 * Complex.I) 2 = -3 := by
      change (1 : ℂ) + (2 * Complex.I) ^ (2 : ℂ) = -3
      rw [← e]; norm_cast
    rw [e2] at h
    have h3 : ¬(PowerExtension.complexWithHeads E).powDefined (-3) (2 * 2 : ℂ)⁻¹ := fun h => by
      rcases h with h | ⟨-, k, hk⟩
      · rcases h with h | h <;> norm_num at h
      · exact two_inv_ne_int (2 * k) (by push_cast; rw [← hk]; norm_num)
    exact h.1.1.2.2.elim (fun h => absurd h.1 (by decide)) h3

end OSR.Toolkit
