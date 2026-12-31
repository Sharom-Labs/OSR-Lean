module

public import OSR.Toolkit.LogarithmicDerivative
import OSR.RubiExtension.Exponentials.BinomialKernel

@[expose] public section

namespace OSR.RubiExtension.Exponentials

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A Rubi normalization step: move the quotient of two angle products with the
same logarithmic slope outside the residual integral, in the same variable. -/
theorem normalize_angle_product {U H W Φ : 𝕜 → 𝕜} {t ℓ : 𝕜}
    (hU : HasLogarithmicDerivativeAsLeftFactorAt U ℓ t)
    (hH : HasLogarithmicDerivativeAsLeftFactorAt H ℓ t)
    (hΦ : HasDerivAt Φ (W t * H t) t) :
    HasDerivAt (fun x => U x / H x * Φ x) (W t * U t) t := by
  have hK := (hU.mul hH.inv).deriv
  simp only [add_neg_cancel, zero_mul] at hK
  simp only [div_eq_mul_inv]
  refine (hK.mul hΦ).congr_deriv ?_
  have hH₀ := hH.ne_zero
  field_simp
  simp

/-- Equal orders on two bases combine to a residual single power if their
base product equals the new base. This is a quotient, not a power identity. -/
theorem normalize_equal_orders (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {U V L W Φ : 𝕜 → 𝕜} {t n u' v' l' : 𝕜}
    (hU : HasDerivAt U u' t) (hV : HasDerivAt V v' t) (hL : HasDerivAt L l' t)
    (hEq : (fun v => U v * V v) =ᶠ[𝓝 t] L)
    (hUp : P.powDefined (U t) n) (hVp : P.powDefined (V t) n) (hLp : P.powDefined (L t) n)
    (hΦ : HasDerivAt Φ (W t * P.pow (L t) n) t) :
    HasDerivAt (fun v => (P.pow (U v) n * P.pow (V v) n) / P.pow (L v) n * Φ v)
      (W t * (P.pow (U t) n * P.pow (V t) n)) t := by
  have hL' := HasLogarithmicDerivativeAsLeftFactorAt.of_hasDerivAt (K.ne_zero _ _ hLp) hL
  exact normalize_angle_product (logDeriv_two_equal_powers K K₀ hU hV hEq hL' hUp hVp)
    (hL'.pow K hLp (K₀.ne_zero _ _ hLp)) hΦ

/-- If two scaled bases are reciprocal, their equal written powers have zero
logarithmic slope. The normalized residual is the original exponential weight. -/
theorem cancel_reciprocal_orders (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {U V W Φ : 𝕜 → 𝕜} {t n a u' v' : 𝕜}
    (hU : HasDerivAt U u' t) (hV : HasDerivAt V v' t) (ha : a ≠ 0)
    (hEq : (fun v => U v * V v) =ᶠ[𝓝 t] fun _ => a)
    (hUp : P.powDefined (U t) n) (hVp : P.powDefined (V t) n)
    (hΦ : HasDerivAt Φ (W t) t) :
    HasDerivAt (fun v => (P.pow (U v) n * P.pow (V v) n) * Φ v)
      (W t * (P.pow (U t) n * P.pow (V t) n)) t := by
  have hA : HasLogarithmicDerivativeAsLeftFactorAt (fun _ => a) 0 t :=
    ⟨ha, by simpa using hasDerivAt_const t a⟩
  have hUV := (logDeriv_two_equal_powers K K₀ hU hV hEq hA hUp hVp).deriv
  simp only [mul_zero, zero_mul] at hUV
  exact (hUV.mul hΦ).congr_deriv (by ring)

/-- Scaled sine/cosecant (or cosine/secant) with a common order. The original
reciprocal still requires the original base to be nonzero. -/
theorem normalize_scaled_reciprocals (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {S W Φ : 𝕜 → 𝕜} {t n f g s' : 𝕜}
    (hS : HasDerivAt S s' t) (hS₀ : S t ≠ 0)
    (hUp : P.powDefined (f * S t) n) (hVp : P.powDefined (g * (S t)⁻¹) n)
    (hΦ : HasDerivAt Φ (W t) t) :
    HasDerivAt (fun v => (P.pow (f * S v) n * P.pow (g * (S v)⁻¹) n) * Φ v)
      (W t * (P.pow (f * S t) n * P.pow (g * (S t)⁻¹) n)) t := by
  have hf : f ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hUp)
  have hg : g ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hVp)
  refine cancel_reciprocal_orders K K₀ (hS.const_mul f) ((hS.inv hS₀).const_mul g)
    (mul_ne_zero hf hg) ?_ hUp hVp hΦ
  exact (hS.continuousAt.eventually_ne hS₀).mono (fun v hv => by field_simp)

/-- A cosine and its tangent combine to one sine power, retaining the scaling
of *both* factors. Applies with `(cos,sin,tan)` or `(cosh,sinh,tanh)`. -/
theorem normalize_scaled_tangent_pair (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {C S W Φ : 𝕜 → 𝕜} {t n f g c' s' : 𝕜}
    (hC : HasDerivAt C c' t) (hS : HasDerivAt S s' t) (hC₀ : C t ≠ 0)
    (hUp : P.powDefined (f * C t) n) (hVp : P.powDefined (g * (S t * (C t)⁻¹)) n)
    (hLp : P.powDefined (f * g * S t) n)
    (hΦ : HasDerivAt Φ (W t * P.pow (f * g * S t) n) t) :
    HasDerivAt (fun v => (P.pow (f * C v) n * P.pow (g * (S v * (C v)⁻¹)) n) /
      P.pow (f * g * S v) n * Φ v)
      (W t * (P.pow (f * C t) n * P.pow (g * (S t * (C t)⁻¹)) n)) t := by
  refine normalize_equal_orders K K₀ (hC.const_mul f) ((hS.mul (hC.inv hC₀)).const_mul g)
    (hS.const_mul (f * g)) ?_ hUp hVp hLp hΦ
  exact (hC.continuousAt.eventually_ne hC₀).mono (fun v hv => by field_simp)

/-- The residual base may instead be `S` or `-S`, so that the existing rule
for an unscaled angle power can apply. The orientation is a constant. -/
theorem normalize_oriented_tangent_pair (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {C S W Φ : 𝕜 → 𝕜} {t n f g σ c' s' : 𝕜}
    (hC : HasDerivAt C c' t) (hS : HasDerivAt S s' t) (hC₀ : C t ≠ 0)
    (hUp : P.powDefined (f * C t) n) (hVp : P.powDefined (g * (S t * (C t)⁻¹)) n)
    (hLp : P.powDefined (σ * S t) n)
    (hΦ : HasDerivAt Φ (W t * P.pow (σ * S t) n) t) :
    HasDerivAt (fun v => (P.pow (f * C v) n * P.pow (g * (S v * (C v)⁻¹)) n) /
      P.pow (σ * S v) n * Φ v)
      (W t * (P.pow (f * C t) n * P.pow (g * (S t * (C t)⁻¹)) n)) t := by
  have hf : f ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hUp)
  have hg : g ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hVp)
  have hσ : σ ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hLp)
  have hL := HasLogarithmicDerivativeAsLeftFactorAt.of_hasDerivAt (f := fun v => σ * S v)
    (K.ne_zero _ _ hLp) (hS.const_mul σ)
  have heq : (fun v => (f * C v) * (g * (S v * (C v)⁻¹))) =ᶠ[𝓝 t] fun v => (f * g / σ) * (σ * S v) :=
    (hC.continuousAt.eventually_ne hC₀).mono (fun v hv => by field_simp)
  exact normalize_angle_product (logDeriv_two_equal_powers K K₀ (hC.const_mul f)
    ((hS.mul (hC.inv hC₀)).const_mul g) heq (logDeriv_const_mul hL (div_ne_zero (mul_ne_zero hf hg) hσ)) hUp hVp)
    (hL.pow K hLp (K₀.ne_zero _ _ hLp)) hΦ

/-- A constant scale on an angle power can be transferred to a quotient. `σ`
is the (parameter-selected) orientation of the remaining angle base. -/
theorem normalize_scaled_power (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {U W Φ : 𝕜 → 𝕜} {t ℓ f σ p : 𝕜}
    (hU : HasLogarithmicDerivativeAsLeftFactorAt U ℓ t)
    (hf : P.powDefined (f * U t) p) (hσ : P.powDefined (σ * U t) p)
    (hΦ : HasDerivAt Φ (W t * P.pow (σ * U t) p) t) :
    HasDerivAt (fun x => P.pow (f * U x) p / P.pow (σ * U x) p * Φ x)
      (W t * P.pow (f * U t) p) t := by
  have hf₀ := left_ne_zero_of_mul (K.ne_zero _ _ hf)
  have hσ₀ := left_ne_zero_of_mul (K.ne_zero _ _ hσ)
  exact normalize_angle_product ((logDeriv_const_mul hU hf₀).pow K hf (K₀.ne_zero _ _ hf))
    ((logDeriv_const_mul hU hσ₀).pow K hσ (K₀.ne_zero _ _ hσ)) hΦ

/-- Two occurrences of one base, with their coefficients and branches unsplit,
normalize to one occurrence with the sum of the orders. -/
theorem normalize_same_base_orders (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {U W Φ : 𝕜 → 𝕜} {t ℓ f g σ p q : 𝕜}
    (hU : HasLogarithmicDerivativeAsLeftFactorAt U ℓ t)
    (hf : P.powDefined (f * U t) p) (hg : P.powDefined (g * U t) q)
    (hσ : P.powDefined (σ * U t) (p + q))
    (hΦ : HasDerivAt Φ (W t * P.pow (σ * U t) (p + q)) t) :
    HasDerivAt (fun x => (P.pow (f * U x) p * P.pow (g * U x) q) / P.pow (σ * U x) (p + q) * Φ x)
      (W t * (P.pow (f * U t) p * P.pow (g * U t) q)) t := by
  have hf₀ := left_ne_zero_of_mul (K.ne_zero _ _ hf)
  have hg₀ := left_ne_zero_of_mul (K.ne_zero _ _ hg)
  have hσ₀ := left_ne_zero_of_mul (K.ne_zero _ _ hσ)
  have hP := (logDeriv_const_mul hU hf₀).pow K hf (K₀.ne_zero _ _ hf)
  have hQ := (logDeriv_const_mul hU hg₀).pow K hg (K₀.ne_zero _ _ hg)
  have hPQ : HasLogarithmicDerivativeAsLeftFactorAt
      (fun x => P.pow (f * U x) p * P.pow (g * U x) q) ((p + q) * ℓ) t := by
    rw [add_mul]
    exact hP.mul hQ
  exact normalize_angle_product hPQ
    ((logDeriv_const_mul hU hσ₀).pow K hσ (K₀.ne_zero _ _ hσ)) hΦ

/-- Reciprocal powers at different orders leave a single power of order `p-q`.
The residual uses the same variable and never rematches the two-factor rule. -/
theorem normalize_reciprocal_orders (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {U W Φ : 𝕜 → 𝕜} {t ℓ f g σ p q : 𝕜}
    (hU : HasLogarithmicDerivativeAsLeftFactorAt U ℓ t)
    (hf : P.powDefined (f * U t) p) (hg : P.powDefined (g * (U t)⁻¹) q)
    (hσ : P.powDefined (σ * U t) (p - q))
    (hΦ : HasDerivAt Φ (W t * P.pow (σ * U t) (p - q)) t) :
    HasDerivAt (fun x => (P.pow (f * U x) p * P.pow (g * (U x)⁻¹) q) / P.pow (σ * U x) (p - q) * Φ x)
      (W t * (P.pow (f * U t) p * P.pow (g * (U t)⁻¹) q)) t := by
  have hf₀ := left_ne_zero_of_mul (K.ne_zero _ _ hf)
  have hg₀ := left_ne_zero_of_mul (K.ne_zero _ _ hg)
  have hσ₀ := left_ne_zero_of_mul (K.ne_zero _ _ hσ)
  have hP := (logDeriv_const_mul hU hf₀).pow K hf (K₀.ne_zero _ _ hf)
  have hQ := (logDeriv_const_mul hU.inv hg₀).pow K hg (K₀.ne_zero _ _ hg)
  have hPQ : HasLogarithmicDerivativeAsLeftFactorAt
      (fun x => P.pow (f * U x) p * P.pow (g * (U x)⁻¹) q) ((p - q) * ℓ) t := by
    rw [sub_mul, sub_eq_add_neg, ← mul_neg]
    exact hP.mul hQ
  exact normalize_angle_product hPQ
    ((logDeriv_const_mul hU hσ₀).pow K hσ (K₀.ne_zero _ _ hσ)) hΦ

/-- Route unequal orders to a positive-order reciprocal with a pure exponential
weight. The old and new weights have the same constant logarithmic rate. -/
theorem normalize_to_reciprocal_chart (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {U W E Φ : 𝕜 → 𝕜} {t ℓ r f g p q : 𝕜}
    (hU : HasLogarithmicDerivativeAsLeftFactorAt U ℓ t)
    (hW : HasLogarithmicDerivativeAsLeftFactorAt W r t)
    (hE : HasLogarithmicDerivativeAsLeftFactorAt E r t)
    (hf : P.powDefined (f * U t) p) (hg : P.powDefined (g * (U t)⁻¹) q)
    (hR : P.powDefined (U t)⁻¹ (q - p))
    (hΦ : HasDerivAt Φ (E t * P.pow (U t)⁻¹ (q - p)) t) :
    HasDerivAt (fun x => (W x * P.pow (f * U x) p * P.pow (g * (U x)⁻¹) q /
        (E x * P.pow (U x)⁻¹ (q - p))) * Φ x)
      (W t * P.pow (f * U t) p * P.pow (g * (U t)⁻¹) q) t := by
  have hf₀ := left_ne_zero_of_mul (K.ne_zero _ _ hf)
  have hg₀ := left_ne_zero_of_mul (K.ne_zero _ _ hg)
  have hP := (logDeriv_const_mul hU hf₀).pow K hf (K₀.ne_zero _ _ hf)
  have hQ := (logDeriv_const_mul hU.inv hg₀).pow K hg (K₀.ne_zero _ _ hg)
  have hR' := hU.inv.pow K hR (K₀.ne_zero _ _ hR)
  have hs : r + p * ℓ + q * -ℓ = r + (q - p) * -ℓ := by ring
  have hD := (hW.mul hP).mul hQ
  rw [hs] at hD
  simpa only [one_mul] using normalize_angle_product (W := fun _ => 1) hD (hE.mul hR') (by simpa using hΦ)

/-- An angle head contributes a fixed integer combination of the sine and
cosine slopes. The conserved orders determine the two residual powers. -/
theorem normalize_two_angle_orders (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {U V S C W Φ : 𝕜 → 𝕜} {t ℓs ℓc p q m n a b c d : 𝕜}
    (hm : m = p * a + q * c) (hn : n = p * b + q * d)
    (hU : HasLogarithmicDerivativeAsLeftFactorAt U (a * ℓs + b * ℓc) t)
    (hV : HasLogarithmicDerivativeAsLeftFactorAt V (c * ℓs + d * ℓc) t)
    (hS : HasLogarithmicDerivativeAsLeftFactorAt S ℓs t)
    (hC : HasLogarithmicDerivativeAsLeftFactorAt C ℓc t)
    (hUp : P.powDefined (U t) p) (hVq : P.powDefined (V t) q)
    (hSm : P.powDefined (S t) m) (hCn : P.powDefined (C t) n)
    (hΦ : HasDerivAt Φ (W t * (P.pow (S t) m * P.pow (C t) n)) t) :
    HasDerivAt (fun x => (P.pow (U x) p * P.pow (V x) q) /
      (P.pow (S x) m * P.pow (C x) n) * Φ x) (W t * (P.pow (U t) p * P.pow (V t) q)) t := by
  have hUV := (hU.pow K hUp (K₀.ne_zero _ _ hUp)).mul (hV.pow K hVq (K₀.ne_zero _ _ hVq))
  have hSC := (hS.pow K hSm (K₀.ne_zero _ _ hSm)).mul (hC.pow K hCn (K₀.ne_zero _ _ hCn))
  refine normalize_angle_product ?_ hSC hΦ
  rw [hm, hn, show (p * a + q * c) * ℓs + (p * b + q * d) * ℓc =
    p * (a * ℓs + b * ℓc) + q * (c * ℓs + d * ℓc) by ring]
  exact hUV

/-- A single quotient head has two residual powers with opposite orders. -/
theorem normalize_single_angle_order (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {U S C W Φ : 𝕜 → 𝕜} {t ℓs ℓc p m n a b : 𝕜}
    (hm : m = p * a) (hn : n = p * b)
    (hU : HasLogarithmicDerivativeAsLeftFactorAt U (a * ℓs + b * ℓc) t)
    (hS : HasLogarithmicDerivativeAsLeftFactorAt S ℓs t)
    (hC : HasLogarithmicDerivativeAsLeftFactorAt C ℓc t)
    (hUp : P.powDefined (U t) p) (hSm : P.powDefined (S t) m) (hCn : P.powDefined (C t) n)
    (hΦ : HasDerivAt Φ (W t * (P.pow (S t) m * P.pow (C t) n)) t) :
    HasDerivAt (fun x => P.pow (U x) p / (P.pow (S x) m * P.pow (C x) n) * Φ x)
      (W t * P.pow (U t) p) t := by
  have hSC := (hS.pow K hSm (K₀.ne_zero _ _ hSm)).mul (hC.pow K hCn (K₀.ne_zero _ _ hCn))
  refine normalize_angle_product ?_ hSC hΦ
  rw [hm, hn, show (p * a) * ℓs + (p * b) * ℓc = p * (a * ℓs + b * ℓc) by ring]
  exact hU.pow K hUp (K₀.ne_zero _ _ hUp)

/-- Reciprocal angle heads and quotient heads use the same proof, including
when their orders cancel. The logarithmic slopes of the original bases are
kept distinct from the slopes of the two residual terms. -/
theorem normalize_angle_orders_to_one (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {U V S W Φ : 𝕜 → 𝕜} {t ℓs ℓc p q m a b c d : 𝕜}
    (hm : m = p * a + q * c) (hn : p * b + q * d = 0)
    (hU : HasLogarithmicDerivativeAsLeftFactorAt U (a * ℓs + b * ℓc) t)
    (hV : HasLogarithmicDerivativeAsLeftFactorAt V (c * ℓs + d * ℓc) t)
    (hS : HasLogarithmicDerivativeAsLeftFactorAt S ℓs t)
    (hUp : P.powDefined (U t) p) (hVq : P.powDefined (V t) q) (hSm : P.powDefined (S t) m)
    (hΦ : HasDerivAt Φ (W t * P.pow (S t) m) t) :
    HasDerivAt (fun x => (P.pow (U x) p * P.pow (V x) q) / P.pow (S x) m * Φ x)
      (W t * (P.pow (U t) p * P.pow (V t) q)) t := by
  have hUV := (hU.pow K hUp (K₀.ne_zero _ _ hUp)).mul (hV.pow K hVq (K₀.ne_zero _ _ hVq))
  refine normalize_angle_product ?_ (hS.pow K hSm (K₀.ne_zero _ _ hSm)) hΦ
  have h : p * (a * ℓs + b * ℓc) + q * (c * ℓs + d * ℓc) = m * ℓs := by
    calc
      _ = (p * a + q * c) * ℓs + (p * b + q * d) * ℓc := by ring
      _ = _ := by rw [← hm, hn, zero_mul, add_zero]
  rwa [← h]

/-- The sole normalized integrand is the exponential weight when both orders
cancel. In particular, there is no extra domain test on an absent residual. -/
theorem normalize_angle_orders_to_weight (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {U V W Φ : 𝕜 → 𝕜} {t ℓs ℓc p q a b c d : 𝕜}
    (hm : p * a + q * c = 0) (hn : p * b + q * d = 0)
    (hU : HasLogarithmicDerivativeAsLeftFactorAt U (a * ℓs + b * ℓc) t)
    (hV : HasLogarithmicDerivativeAsLeftFactorAt V (c * ℓs + d * ℓc) t)
    (hUp : P.powDefined (U t) p) (hVq : P.powDefined (V t) q)
    (hΦ : HasDerivAt Φ (W t) t) :
    HasDerivAt (fun x => P.pow (U x) p * P.pow (V x) q * Φ x)
      (W t * (P.pow (U t) p * P.pow (V t) q)) t := by
  have hUV := ((hU.pow K hUp (K₀.ne_zero _ _ hUp)).mul (hV.pow K hVq (K₀.ne_zero _ _ hVq))).deriv
  have h : p * (a * ℓs + b * ℓc) + q * (c * ℓs + d * ℓc) = 0 := by
    calc
      _ = (p * a + q * c) * ℓs + (p * b + q * d) * ℓc := by ring
      _ = _ := by rw [hm, hn, zero_mul, zero_mul, add_zero]
  simp only [h, zero_mul] at hUV
  exact (hUV.mul hΦ).congr_deriv (by ring)

/-- A factor of order one is split into its two modes before the remaining
power is integrated. This only distributes addition, never a written power. -/
theorem normalize_linear_angle_factor {W U A B V G H : 𝕜 → 𝕜} {a b t : 𝕜}
    (hV : V t = a * A t + b * B t)
    (hG : HasDerivAt G (A t * W t * U t) t) (hH : HasDerivAt H (B t * W t * U t) t) :
    HasDerivAt (fun x => a * G x + b * H x) (W t * (U t * V t)) t := by
  refine ((hG.const_mul a).add (hH.const_mul b)).congr_deriv ?_
  rw [hV]
  ring

/-- The two residual weights in a linear angle expansion are written as
single exponentials. Addition of exponents here is for `exp`, not a
branch-sensitive split of an angle power. -/
theorem normalize_linear_angle_modes (L : TrigAndExpLaws I)
    {w u U V G H : 𝕜 → 𝕜} {a b t : 𝕜}
    (hV : V t = a * I.exp (u t) + b * I.exp (-u t))
    (hG : HasDerivAt G (I.exp (w t + u t) * U t) t)
    (hH : HasDerivAt H (I.exp (w t - u t) * U t) t) :
    HasDerivAt (fun x => a * G x + b * H x) (I.exp (w t) * (U t * V t)) t := by
  rw [L.exp_add] at hG
  rw [sub_eq_add_neg, L.exp_add] at hH
  refine normalize_linear_angle_factor (W := fun x => I.exp (w x)) (A := fun x => I.exp (u x))
    (B := fun x => I.exp (-u x)) hV (hG.congr_deriv ?_) (hH.congr_deriv ?_) <;> ring

end OSR.RubiExtension.Exponentials
