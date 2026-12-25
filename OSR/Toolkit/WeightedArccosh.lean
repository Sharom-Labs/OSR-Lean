module

public import OSR.Toolkit.FactorSlope
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section

/-! # Integration by parts for `x^m Z(x)^p (a + b arccosh(c x))^n`

`Z^p` is `(d + e x²)^p` with `e = -c² d`, or `(d₁ + e₁ x)^p (d₂ + e₂ x)^p` with `e₁ = c d₁` and `e₂ = -c d₂`. Both are
powers of `-k s²` for `s = √(1 + c x) √(-1 + c x)` and a constant `k`, up to a locally constant factor, and
`arccosh(c x)' = c/s`. `IsArccoshWeightAt` says what the proofs use, so one lemma covers both forms and all terms outside the
integral: every term is a product of powers, and its derivative is the product times the sum of the slopes. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `Z p` are the powers in the integrand, `S p = (1 + c x)^p (-1 + c x)^p`, and `s` is `S (1/2)` at `t`. -/
structure IsArccoshWeightAt (I : FieldInterpretation 𝕜) (P : PowerExtension I) (Z S : 𝕜 → 𝕜 → 𝕜) (Zd : 𝕜 → Prop) (W : 𝕜 → 𝕜)
    (c k s w t : 𝕜) : Prop where
  laws : InterpretationLaws I P
  s_ne : s ≠ 0
  s_sq : s ^ 2 = c ^ 2 * t ^ 2 - 1
  k_ne : k ≠ 0
  ne_W : W t ≠ 0
  deriv : HasDerivAt W (w * s⁻¹) t
  Z_slope : ∀ p, Zd p → HasLogarithmicDerivativeAt (Z p) (p * (2 * c ^ 2 * t * (s ^ 2)⁻¹)) t
  Z_shift : ∀ p r (j : ℤ), Zd p → r = p + j → Zd r ∧ Z r t = Z p t * (-(k * s ^ 2)) ^ j
  S_slope : ∀ p, HasLogarithmicDerivativeAt (S p) (p * (2 * c ^ 2 * t * (s ^ 2)⁻¹)) t
  S_half : ∀ p r, r = p + 2⁻¹ → S r t = S p t * s
  S_defined : ∀ p, P.powDefined (1 + c * t) p ∧ P.powDefined (-1 + c * t) p

namespace IsArccoshWeightAt

variable {Z S : 𝕜 → 𝕜 → 𝕜} {Zd : 𝕜 → Prop} {W : 𝕜 → 𝕜} {c k s w t f m n p m₁ n₁ : 𝕜}

theorem hasLogarithmicDerivativeAt_weight (H : IsArccoshWeightAt I P Z S Zd W c k s w t) : HasLogarithmicDerivativeAt W (w * s⁻¹ * (W t)⁻¹) t :=
  .of_deriv H.deriv H.ne_W

/-- A term outside the integral: a power of `f x`, a factor `g` with the slope `r`, and a power of `W`. -/
theorem hasDerivAt_pow_mul_factor_mul_weight_pow (H : IsArccoshWeightAt I P Z S Zd W c k s w t) {g : 𝕜 → 𝕜} {r : 𝕜} (hx : P.powDefined (f * t) m)
    (hg : HasLogarithmicDerivativeAt g r t) (hw : P.powDefined (W t) n) (i l : ℤ) (h1 : m₁ = m + i) (h3 : n₁ = n + l) :
    HasDerivAt (fun v => P.pow (f * v) m₁ * g v * P.pow (W v) n₁)
      (P.pow (f * t) m * (f * t) ^ i * g t * (P.pow (W t) n * W t ^ l) *
        (m₁ * t⁻¹ + r + n₁ * (w * s⁻¹ * (W t)⁻¹))) t := by
  have x0 := H.laws.pow.ne_zero _ _ hx
  obtain ⟨x1, x2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow H.laws hx i h1
  obtain ⟨w1, w2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow H.laws hw l h3
  have h := ((((IsInverseFunctionWeightAt.hasLogarithmicDerivativeAt_mul_variable (left_ne_zero_of_mul x0) (right_ne_zero_of_mul x0)).pow H.laws x1).mul hg).mul
    (H.hasLogarithmicDerivativeAt_weight.pow H.laws w1)).2
  exact h.congr_deriv (by simp only [x2, w2])

/-- The same with a differentiable factor `g` instead of the power of `f x`. -/
theorem hasDerivAt_factor_mul_weight_pow (H : IsArccoshWeightAt I P Z S Zd W c k s w t) {g : 𝕜 → 𝕜} {g' : 𝕜} (hg : HasDerivAt g g' t)
    (hw : P.powDefined (W t) n) (l : ℤ) (h3 : n₁ = n + l) :
    HasDerivAt (fun v => g v * P.pow (W v) n₁)
      (P.pow (W t) n * W t ^ l * (g' + g t * (n₁ * (w * s⁻¹ * (W t)⁻¹)))) t := by
  obtain ⟨w1, w2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow H.laws hw l h3
  exact (hg.fun_mul (H.hasLogarithmicDerivativeAt_weight.pow H.laws w1).2).congr_deriv (by
    simp only [w2]
    ring)

/-- The factor `Z^p/((1 + c x)^p (-1 + c x)^p)` is locally constant. -/
theorem factor (H : IsArccoshWeightAt I P Z S Zd W c k s w t) (hz : Zd p) :
    HasDerivAt (fun v => Z p v * (S p v)⁻¹) 0 t :=
  ((H.Z_slope p hz).mul (H.S_slope p).inv).hasDerivAt_zero (by ring)

end IsArccoshWeightAt

/-- The values of the two factors at a point near which `arccosh(c x)` is defined. -/
theorem _root_.OSR.FractionalPower.ArccoshDerivativeLaws.arccosh_factors_defined_and_hasDerivAt (hc : ArccoshDerivativeLaws I) (L : InterpretationLaws I P) {c t : 𝕜} (c0 : c ≠ 0)
    (hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (c * v)) :
    (∀ p, P.powDefined (1 + c * t) p ∧ P.powDefined (-1 + c * t) p) ∧
      I.root (1 + c * t) 2 * I.root (-1 + c * t) 2 ≠ 0 ∧
      (I.root (1 + c * t) 2 * I.root (-1 + c * t) 2) ^ 2 = c ^ 2 * t ^ 2 - 1 ∧
      HasDerivAt (fun v => I.fn .arccosh (c * v)) (c * (I.root (1 + c * t) 2 * I.root (-1 + c * t) 2)⁻¹) t := by
  have hu : HasDerivAt (fun v => c * v) c t := by simpa using (hasDerivAt_id' t).const_mul c
  have b0 := hc.ne _ _ _ hN hu c0
  have hf := hN.self_of_nhds
  obtain ⟨h1, h2, a0⟩ := hc.root _ hf
  refine ⟨fun p => ⟨L.root_pow _ _ h2 a0, L.root_pow _ _ h1 b0⟩, mul_ne_zero (L.root_ne_zero h2 a0) (L.root_ne_zero h1 b0), ?_, ?_⟩
  · rw [mul_pow, L.root_sq _ h1, L.root_sq _ h2]
    ring
  · exact ((hc.arccosh _ hf b0).comp t hu).congr_deriv (by rw [mul_inv]; ring)

section
variable {a b c d e d₁ e₁ d₂ e₂ t : 𝕜}

private theorem hasLogarithmicDerivativeAt_pow_mul_pow (L : InterpretationLaws I P) {A B : 𝕜 → 𝕜} {a' b' : 𝕜} (hA : HasDerivAt A a' t) (hB : HasDerivAt B b' t)
    (A0 : A t ≠ 0) (B0 : B t ≠ 0) (p : 𝕜) (h : P.powDefined (A t) p ∧ P.powDefined (B t) p) :
    HasLogarithmicDerivativeAt (fun v => P.pow (A v) p * P.pow (B v) p) (p * (a' * (A t)⁻¹ + b' * (B t)⁻¹)) t :=
  (((HasLogarithmicDerivativeAt.of_deriv hA A0).pow L h.1).mul ((HasLogarithmicDerivativeAt.of_deriv hB B0).pow L h.2)).congr_logarithmic_derivative (by ring)

private theorem pow_add_half_mul_pow_add_half [CharZero 𝕜] (L : InterpretationLaws I P) {A B : 𝕜} (h : ∀ p, P.powDefined A p ∧ P.powDefined B p) (p r : 𝕜)
    (hr : r = p + 2⁻¹) : P.pow A r * P.pow B r = P.pow A p * P.pow B p * (I.root A 2 * I.root B 2) := by
  have A0 := L.pow.ne_zero _ _ (h 0).1
  have B0 := L.pow.ne_zero _ _ (h 0).2
  rw [hr, (L.alg.add _ _ _ (h p).1 (h _).1).2, (L.alg.add _ _ _ (h p).2 (h _).2).2, L.pow_half _ A0, L.pow_half _ B0]
  ring

theorem IsArccoshWeightAt.of_quadratic_radicand [CharZero 𝕜] (L : InterpretationLaws I P) (hc : ArccoshDerivativeLaws I) (c0 : c ≠ 0)
    (hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (c * v)) (he : c ^ 2 * d + e = 0) (hY : d + e * t ^ 2 ≠ 0)
    (hW : a + b * I.fn .arccosh (c * t) ≠ 0) :
    IsArccoshWeightAt I P (fun p v => P.pow (d + e * v ^ 2) p)
      (fun p v => P.pow (1 + c * v) p * P.pow (-1 + c * v) p) (fun p => P.powDefined (d + e * t ^ 2) p)
      (fun v => a + b * I.fn .arccosh (c * v)) c d (I.root (1 + c * t) 2 * I.root (-1 + c * t) 2) (b * c) t := by
  obtain ⟨h1, h2, h3, h4⟩ := hc.arccosh_factors_defined_and_hasDerivAt L c0 hN
  have A0 := L.pow.ne_zero _ _ (h1 0).1
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have eY : d + e * t ^ 2 = -(d * (I.root (1 + c * t) 2 * I.root (-1 + c * t) 2) ^ 2) := by
    rw [h3]
    linear_combination t ^ 2 * he
  have d0 : d ≠ 0 := fun h => hY (by rw [eY, h]; ring)
  have dA : HasDerivAt (fun v => 1 + c * v) c t := by simpa using ((hasDerivAt_id' t).const_mul c).const_add 1
  have dB : HasDerivAt (fun v => -1 + c * v) c t := by simpa using ((hasDerivAt_id' t).const_mul c).const_add (-1)
  have ds : c * (1 + c * t)⁻¹ + c * (-1 + c * t)⁻¹ =
      2 * c ^ 2 * t * ((I.root (1 + c * t) 2 * I.root (-1 + c * t) 2) ^ 2)⁻¹ := by
    rw [h3, show c ^ 2 * t ^ 2 - 1 = (1 + c * t) * (-1 + c * t) by ring]
    field_simp
    ring
  have dY : HasDerivAt (fun v => d + e * v ^ 2) (e * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul e).const_add d
  refine ⟨L, h2, h3, d0, hW, ((h4.const_mul b).const_add a).congr_deriv (by ring), fun p hp => ?_, fun p r j hp hr => ?_,
    fun p => (hasLogarithmicDerivativeAt_pow_mul_pow L dA dB A0 B0 p (h1 p)).congr_logarithmic_derivative (by rw [ds]), fun p r hr => pow_add_half_mul_pow_add_half L h1 p r hr, h1⟩
  · refine ((HasLogarithmicDerivativeAt.of_deriv dY hY).pow L hp).congr_logarithmic_derivative ?_
    rw [eY, show e = -(c ^ 2 * d) by linear_combination he]
    field_simp
  · obtain ⟨q1, q2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hp j hr
    exact ⟨q1, by rw [← eY]; exact q2⟩

theorem IsArccoshWeightAt.of_two_linear_radicands [CharZero 𝕜] (L : InterpretationLaws I P) (hc : ArccoshDerivativeLaws I) (c0 : c ≠ 0)
    (hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (c * v)) (h₁ : e₁ = c * d₁) (h₂ : e₂ = -1 * c * d₂)
    (hU : d₁ + e₁ * t ≠ 0) (hV : d₂ + e₂ * t ≠ 0) (hW : a + b * I.fn .arccosh (c * t) ≠ 0) :
    IsArccoshWeightAt I P (fun p v => P.pow (d₁ + e₁ * v) p * P.pow (d₂ + e₂ * v) p)
      (fun p v => P.pow (1 + c * v) p * P.pow (-1 + c * v) p)
      (fun p => P.powDefined (d₁ + e₁ * t) p ∧ P.powDefined (d₂ + e₂ * t) p)
      (fun v => a + b * I.fn .arccosh (c * v)) c (d₁ * d₂) (I.root (1 + c * t) 2 * I.root (-1 + c * t) 2) (b * c) t := by
  obtain ⟨h1, h2, h3, h4⟩ := hc.arccosh_factors_defined_and_hasDerivAt L c0 hN
  have A0 := L.pow.ne_zero _ _ (h1 0).1
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have eU : d₁ + e₁ * t = d₁ * (1 + c * t) := by rw [h₁]; ring
  have eV : d₂ + e₂ * t = -d₂ * (-1 + c * t) := by rw [h₂]; ring
  have eY : (d₁ + e₁ * t) * (d₂ + e₂ * t) = -(d₁ * d₂ * (I.root (1 + c * t) 2 * I.root (-1 + c * t) 2) ^ 2) := by
    rw [h3, eU, eV]
    ring
  have k1 : d₁ ≠ 0 := fun h => hU (by rw [eU, h, zero_mul])
  have k2 : d₂ ≠ 0 := fun h => hV (by rw [eV, h, neg_zero, zero_mul])
  have dA : HasDerivAt (fun v => 1 + c * v) c t := by simpa using ((hasDerivAt_id' t).const_mul c).const_add 1
  have dB : HasDerivAt (fun v => -1 + c * v) c t := by simpa using ((hasDerivAt_id' t).const_mul c).const_add (-1)
  have dU : HasDerivAt (fun v => d₁ + e₁ * v) e₁ t := by simpa using ((hasDerivAt_id' t).const_mul e₁).const_add d₁
  have dV : HasDerivAt (fun v => d₂ + e₂ * v) e₂ t := by simpa using ((hasDerivAt_id' t).const_mul e₂).const_add d₂
  have ds : c * (1 + c * t)⁻¹ + c * (-1 + c * t)⁻¹ =
      2 * c ^ 2 * t * ((I.root (1 + c * t) 2 * I.root (-1 + c * t) 2) ^ 2)⁻¹ := by
    rw [h3, show c ^ 2 * t ^ 2 - 1 = (1 + c * t) * (-1 + c * t) by ring]
    field_simp
    ring
  refine ⟨L, h2, h3, mul_ne_zero k1 k2, hW, ((h4.const_mul b).const_add a).congr_deriv (by ring), fun p hp => ?_,
    fun p r j hp hr => ?_,
    fun p => (hasLogarithmicDerivativeAt_pow_mul_pow L dA dB A0 B0 p (h1 p)).congr_logarithmic_derivative (by rw [ds]), fun p r hr => pow_add_half_mul_pow_add_half L h1 p r hr, h1⟩
  · refine (hasLogarithmicDerivativeAt_pow_mul_pow L dU dV hU hV p hp).congr_logarithmic_derivative ?_
    rw [← ds, eU, eV, h₁, h₂]
    field_simp
  · obtain ⟨q1, q2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hp.1 j hr
    obtain ⟨q3, q4⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hp.2 j hr
    refine ⟨⟨q1, q3⟩, ?_⟩
    rw [← eY, mul_zpow]
    rw [q2, q4]
    ring

/-- A cube, from the square. -/
theorem cube_eq_mul_of_sq_eq {A x : 𝕜} (h : A ^ 2 = x) : A ^ 3 = A * x := by rw [← h]; ring

/-- A fourth power, from the square. -/
theorem pow_four_eq_sq_of_sq_eq {A x : 𝕜} (h : A ^ 2 = x) : A ^ 4 = x ^ 2 := by rw [← h]; ring

theorem hasDerivAt_root_comp (ic : InverseFunctionDerivativeLaws I) {f : 𝕜 → 𝕜} {f' : 𝕜} (hf : HasDerivAt f f' t) (h : I.rootDefined (f t) 2)
    (h0 : f t ≠ 0) : HasDerivAt (fun v => I.root (f v) 2) (2⁻¹ * (I.root (f t) 2)⁻¹ * f') t :=
  (ic.root (f t) h h0).comp t hf

/-- `√(1 + c x) √(-1 + c x)` has the slope `c² x/s²`. -/
theorem _root_.OSR.FractionalPower.ArccoshDerivativeLaws.hasLogarithmicDerivativeAt_arccosh_roots (hc : ArccoshDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) (L : InterpretationLaws I P) (c0 : c ≠ 0)
    (hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (c * v)) :
    HasLogarithmicDerivativeAt (fun v => I.root (1 + c * v) 2 * I.root (-1 + c * v) 2)
      (c ^ 2 * t * ((I.root (1 + c * t) 2 * I.root (-1 + c * t) 2) ^ 2)⁻¹) t := by
  obtain ⟨h1, h2, h3, -⟩ := hc.arccosh_factors_defined_and_hasDerivAt L c0 hN
  obtain ⟨g1, g2, a0⟩ := hc.root _ hN.self_of_nhds
  have b0 := L.pow.ne_zero _ _ (h1 0).2
  have dA : HasDerivAt (fun v => 1 + c * v) c t := by simpa using ((hasDerivAt_id' t).const_mul c).const_add 1
  have dB : HasDerivAt (fun v => -1 + c * v) c t := by simpa using ((hasDerivAt_id' t).const_mul c).const_add (-1)
  have q1 := hasDerivAt_root_comp ic dA g2 a0
  have q2 := hasDerivAt_root_comp ic dB g1 b0
  refine ⟨h2, (q1.fun_mul q2).congr_deriv ?_⟩
  beta_reduce
  have r1 := left_ne_zero_of_mul h2
  have r2 := right_ne_zero_of_mul h2
  have e1 := L.root_sq _ g1
  have e2 := L.root_sq _ g2
  generalize I.root (1 + c * t) 2 = A at *
  generalize I.root (-1 + c * t) 2 = B at *
  have h := L.fn.half
  have h2' : (2 : 𝕜) ≠ 0 := fun h' => by simp [h'] at h
  field_simp
  linear_combination e1 + e2

/-- A square root of `d + e x²` has the slope `c² x/s²`. -/
theorem hasLogarithmicDerivativeAt_root_quadratic (hc : ArccoshDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) (L : InterpretationLaws I P) (c0 : c ≠ 0)
    (hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (c * v)) (he : c ^ 2 * d + e = 0)
    (hY : I.rootDefined (d + e * t ^ 2) 2) (Y0 : d + e * t ^ 2 ≠ 0) :
    HasLogarithmicDerivativeAt (fun v => I.root (d + e * v ^ 2) 2)
      (c ^ 2 * t * ((I.root (1 + c * t) 2 * I.root (-1 + c * t) 2) ^ 2)⁻¹) t := by
  obtain ⟨h1, h2, h3, -⟩ := hc.arccosh_factors_defined_and_hasDerivAt L c0 hN
  have r0 := ic.root_ne_zero hY Y0
  have rs := ic.root_sq _ hY
  have dY : HasDerivAt (fun v => d + e * v ^ 2) (e * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul e).const_add d
  have q1 := hasDerivAt_root_comp ic dY hY Y0
  refine ⟨r0, q1.congr_deriv ?_⟩
  beta_reduce
  have s0 := pow_ne_zero 2 h2
  rw [h3] at s0 ⊢
  have s1 : t ^ 2 * c ^ 2 - 1 ≠ 0 := by rwa [mul_comm] at s0
  have h := L.fn.half
  have h2' : (2 : 𝕜) ≠ 0 := fun h' => by simp [h'] at h
  generalize I.root (d + e * t ^ 2) 2 = R at *
  field_simp
  rw [rs]
  linear_combination -t * he

/-- The product of the square roots of `d₁ + e₁ x` and `d₂ + e₂ x` has the slope `c² x/s²`. -/
theorem hasLogarithmicDerivativeAt_root_linear_mul_root_linear (hc : ArccoshDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) (L : InterpretationLaws I P) (c0 : c ≠ 0)
    (hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (c * v)) (h₁ : e₁ = c * d₁) (h₂ : e₂ = -1 * c * d₂)
    (hU : I.rootDefined (d₁ + e₁ * t) 2) (hV : I.rootDefined (d₂ + e₂ * t) 2) (U0 : d₁ + e₁ * t ≠ 0)
    (V0 : d₂ + e₂ * t ≠ 0) :
    HasLogarithmicDerivativeAt (fun v => I.root (d₁ + e₁ * v) 2 * I.root (d₂ + e₂ * v) 2)
      (c ^ 2 * t * ((I.root (1 + c * t) 2 * I.root (-1 + c * t) 2) ^ 2)⁻¹) t := by
  obtain ⟨h1, h2, h3, -⟩ := hc.arccosh_factors_defined_and_hasDerivAt L c0 hN
  have a0 := L.pow.ne_zero _ _ (h1 0).1
  have b0 := L.pow.ne_zero _ _ (h1 0).2
  have r1 := ic.root_ne_zero hU U0
  have r2 := ic.root_ne_zero hV V0
  have e1 := ic.root_sq _ hU
  have e2 := ic.root_sq _ hV
  have dU : HasDerivAt (fun v => d₁ + e₁ * v) e₁ t := by simpa using ((hasDerivAt_id' t).const_mul e₁).const_add d₁
  have dV : HasDerivAt (fun v => d₂ + e₂ * v) e₂ t := by simpa using ((hasDerivAt_id' t).const_mul e₂).const_add d₂
  have eU : d₁ + e₁ * t = d₁ * (1 + c * t) := by rw [h₁]; ring
  have eV : d₂ + e₂ * t = -d₂ * (-1 + c * t) := by rw [h₂]; ring
  have k1 : d₁ ≠ 0 := fun h => U0 (by rw [eU, h, zero_mul])
  have k2 : d₂ ≠ 0 := fun h => V0 (by rw [eV, h, neg_zero, zero_mul])
  have q1 := hasDerivAt_root_comp ic dU hU U0
  have q2 := hasDerivAt_root_comp ic dV hV V0
  refine ⟨mul_ne_zero r1 r2, (q1.fun_mul q2).congr_deriv ?_⟩
  beta_reduce
  clear q1 q2
  rw [h3, show c ^ 2 * t ^ 2 - 1 = (1 + c * t) * (-1 + c * t) by ring]
  have h := L.fn.half
  have h2' : (2 : 𝕜) ≠ 0 := fun h' => by simp [h'] at h
  generalize I.root (d₁ + e₁ * t) 2 = A at *
  generalize I.root (d₂ + e₂ * t) 2 = B at *
  have q1 : A⁻¹ * e₁ = A * (c * (1 + c * t)⁻¹) := by
    field_simp
    rw [e1, eU, h₁]
    ring
  have q2 : B⁻¹ * e₂ = B * (c * (-1 + c * t)⁻¹) := by
    field_simp
    rw [e2, eV, h₂]
    ring
  rw [show 2⁻¹ * A⁻¹ * e₁ * B + A * (2⁻¹ * B⁻¹ * e₂) = 2⁻¹ * (A⁻¹ * e₁) * B + 2⁻¹ * A * (B⁻¹ * e₂) by ring, q1, q2]
  field_simp
  ring

end

end OSR.Toolkit
