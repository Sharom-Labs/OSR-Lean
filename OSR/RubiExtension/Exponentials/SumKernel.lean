module

public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LogarithmicDerivative
public import OSR.Toolkit.SubstitutionRule
import OSR.RubiExtension.Exponentials.BinomialKernel

@[expose] public section

noncomputable section

namespace OSR.RubiExtension.Exponentials

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- Argument of the Gauss head with the `A exp(u)` mode factored out. -/
def sumArgument (I : FieldInterpretation 𝕜) (A B u : 𝕜) : 𝕜 := -(B / A) * I.exp (-2 * u)

private theorem mode_factorization (C : TrigAndExpLaws I)
    {L : 𝕜 → 𝕜} {A B d e t : 𝕜} (hA : A ≠ 0)
    (hL : ∀ v, L v = A * I.exp (d + e * v) + B * I.exp (-(d + e * v))) :
    let V := fun v => I.exp (d + e * v)
    let z := fun v => sumArgument I A B (d + e * v)
    HasLogarithmicDerivativeAsLeftFactorAt V e t ∧ HasDerivAt z ((-2 * e) * z t) t ∧
      (L =ᶠ[𝓝 t] fun v => A * (V v * (1 - z v))) := by
  dsimp only
  have hd : HasDerivAt (fun v => d + e * v) e t := by
    simpa using ((hasDerivAt_id t).const_mul e).const_add d
  refine ⟨⟨C.exp_ne _, ((C.exp _).comp t hd).congr_deriv (mul_comm _ _)⟩, ?_, .of_forall fun v => ?_⟩
  · exact (((C.exp _).comp t (hd.const_mul (-2))).const_mul (-(B / A))).congr_deriv (by simp [sumArgument]; ring)
  · simp only [hL, sumArgument]
    rw [show -2 * (d + e * v) = -(d + e * v) + -(d + e * v) by ring,
      C.exp_add (-(d + e * v)) (-(d + e * v)), C.exp_neg]
    have hV0 := C.exp_ne (d + e * v)
    field_simp
    ring

private theorem mode_rate_ne_zero (C : TrigAndExpLaws I) {e : 𝕜} (he : e ≠ 0) : -2 * e ≠ 0 := by
  refine mul_ne_zero (neg_ne_zero.mpr fun h => ?_) he
  have h' := C.half
  rw [h, mul_zero] at h'
  exact zero_ne_one h'

/-- Factoring the other mode uses the same rule with `(A,B,u,e)` replaced by `(B,A,-u,-e)`. -/
theorem sum_antiderivative (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    (C : TrigAndExpLaws I) (H : Hypergeometric2F1DerivativeLaws I P G Off)
    {W L : 𝕜 → 𝕜} {A B d e n rate β t : 𝕜}
    (hA : A ≠ 0) (he : e ≠ 0) (hβ : ¬IsNonpositiveInteger β) (hr : β * (-2 * e) = rate + n * e)
    (hW : HasDerivAt W (rate * W t) t)
    (hL : ∀ v, L v = A * I.exp (d + e * v) + B * I.exp (-(d + e * v)))
    (hp : P.powDefined (L t) n) (hq : P.powDefined (1 - sumArgument I A B (d + e * t)) n)
    (hc : Off (sumArgument I A B (d + e * t)) ∨ IsNonpositiveInteger (-n)) :
    HasDerivAt (fun v => (W v * (P.pow (L v) n * (P.pow (1 - sumArgument I A B (d + e * v)) n)⁻¹)) *
      (β * (-2 * e))⁻¹ * G (-n) β (β + 1) (sumArgument I A B (d + e * v))) (W t * P.pow (L t) n) t := by
  obtain ⟨hV, hz, hL⟩ := mode_factorization (t := t) C hA hL
  exact binomial_antiderivative K K₀ H hA (mode_rate_ne_zero C he) hβ hr hW hV hz hL hp hq hc

/-- The equal-order product rule uses the two modes of the product of the
bases, not a power of that product. This distinction preserves branches. -/
theorem equal_orders_of_two_modes (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    (C : TrigAndExpLaws I) (H : Hypergeometric2F1DerivativeLaws I P G Off)
    {W U V : 𝕜 → 𝕜} {A B d e n rate β t u' v' : 𝕜}
    (hA : A ≠ 0) (he : e ≠ 0) (hβ : ¬IsNonpositiveInteger β) (hr : β * (-2 * e) = rate + n * e)
    (hW : HasDerivAt W (rate * W t) t) (hU : HasDerivAt U u' t) (hV : HasDerivAt V v' t)
    (hUV : ∀ v, U v * V v = A * I.exp (d + e * v) + B * I.exp (-(d + e * v)))
    (hUp : P.powDefined (U t) n) (hVp : P.powDefined (V t) n) :
    let z := fun v => sumArgument I A B (d + e * v)
    P.powDefined (1 - z t) n → (Off (z t) ∨ IsNonpositiveInteger (-n)) →
    HasDerivAt (fun v => (W v * (P.pow (U v) n * P.pow (V v) n * (P.pow (1 - z v) n)⁻¹)) *
      (β * (-2 * e))⁻¹ * G (-n) β (β + 1) (z v)) (W t * (P.pow (U t) n * P.pow (V t) n)) t := by
  intro z hq hc
  obtain ⟨hV', hz, hL⟩ := mode_factorization (t := t) C hA hUV
  exact two_equal_powers_antiderivative K K₀ H hA (mode_rate_ne_zero C he) hβ hr hW hU hV hV' hz hL hUp hVp hq hc

/-- When `rate = -(n+2)e`, the factored sum has normalized order one.
Multiplication by `1/z` removes the normalized exponential. -/
theorem sum_rate_eq_argument_rate (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    (C : TrigAndExpLaws I) {W L : 𝕜 → 𝕜} {A B d e n rate t : 𝕜}
    (hA : A ≠ 0) (hB : B ≠ 0) (he : e ≠ 0) (hn : n + 1 ≠ 0) (hr : -2 * e = rate + n * e)
    (hW : HasDerivAt W (rate * W t) t)
    (hL : ∀ v, L v = A * I.exp (d + e * v) + B * I.exp (-(d + e * v)))
    (hp : P.powDefined (L t) n) :
    let z := fun v => sumArgument I A B (d + e * v)
    P.powDefined (1 - z t) n →
    HasDerivAt (fun v => -(W v * (P.pow (L v) n * (P.pow (1 - z v) n)⁻¹) * (z v)⁻¹) *
      ((-2 * e) * (n + 1))⁻¹ * P.pow (1 - z v) (n + 1)) (W t * P.pow (L t) n) t := by
  intro z hq
  obtain ⟨hV, hz, hL⟩ := mode_factorization (t := t) C hA hL
  have hz₀ : z t ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hB hA)) (C.exp_ne _)
  exact binomial_rate_eq_argument_rate K K₀ hA (mode_rate_ne_zero C he) hn hr hW hV hz hz₀ hL hp hq

/-- The elementary normalized-rate-one rule with either orientation,
written as a quotient of the original density by the normalized density. -/
theorem signed_sum_rate_one (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    (C : TrigAndExpLaws I) {W L : 𝕜 → 𝕜} {g f s d e n rate t : 𝕜}
    (hs : s = 1 ∨ s = -1) (he : s * e ≠ 0) (hn : n + 1 ≠ 0)
    (hr : -2 * (s * e) = rate + n * (s * e)) (hW : HasDerivAt W (rate * W t) t)
    (hL : ∀ v, L v = ((g + f) * (2 : 𝕜)⁻¹) * I.exp (d + e * v) + ((g - f) * (2 : 𝕜)⁻¹) * I.exp (-(d + e * v))) :
    let A := (g + s * f) * (2 : 𝕜)⁻¹
    let B := (g - s * f) * (2 : 𝕜)⁻¹
    let z := fun v => sumArgument I A B (s * d + s * e * v)
    A ≠ 0 → B ≠ 0 → P.powDefined (L t) n → P.powDefined (1 - z t) n →
    HasDerivAt (fun v => -(W v * P.pow (L v) n / (z v * P.pow (1 - z v) n)) *
      (P.pow (1 - z v) (n + 1) / ((-2 * (s * e)) * (n + 1)))) (W t * P.pow (L t) n) t := by
  intro A B z hA hB hp hq
  have h := sum_rate_eq_argument_rate K K₀ C hA hB he hn hr hW (d := s * d) (L := L)
    (fun v => by
      rw [hL]
      dsimp only [A, B]
      rcases hs with rfl | rfl
      · simp
      · simp [sub_eq_add_neg, neg_add, add_comm]) hp hq
  convert h using 1
  funext v
  simp only [div_eq_mul_inv, mul_inv_rev, mul_neg, neg_mul]
  ring

/-- The hyperbolic sum has the two coefficients `(g+f)/2` and `(g-f)/2`. -/
theorem hyperbolic_sum_modes (C : TrigAndExpLaws I) (g f u : 𝕜) :
    g * I.fn .cosh u + f * I.fn .sinh u =
      ((g + f) * (2 : 𝕜)⁻¹) * I.exp u + ((g - f) * (2 : 𝕜)⁻¹) * I.exp (-u) := by
  rw [C.cosh_exp, C.sinh_exp, C.exp_neg]
  ring

/-- Varying the exponent of a *constant* nonzero complex base does not differentiate its log. -/
theorem complex_weight_deriv {F c a b t : ℂ} (hF : F ≠ 0) :
    HasDerivAt (fun v => F ^ (c * (a + b * v)))
      ((b * c * Complex.log F) * F ^ (c * (a + b * t))) t := by
  simp only [Complex.cpow_def_of_ne_zero hF]
  exact ((Complex.hasDerivAt_exp _).comp t (((((hasDerivAt_id t).const_mul b).const_add a).const_mul c).const_mul (Complex.log F))).congr_deriv (by simp only [id_eq]; ring)

/-- Written primitive: the quotient retains the original power on the chosen branch. -/
def sumPrimitive (P : PowerExtension I) (G : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜)
    (W L z : 𝕜 → 𝕜) (n β e v : 𝕜) : 𝕜 :=
  (W v * (P.pow (L v) n * (P.pow (1 - z v) n)⁻¹)) *
    (β * (-2 * e))⁻¹ * G (-n) β (β + 1) (z v)

/-- The real weight on its written logarithmic domain. -/
theorem real_weight_deriv {F c a b t : ℝ} (hF : 0 < F) :
    HasDerivAt (fun v => F ^ (c * (a + b * v)))
      ((b * c * Real.log F) * F ^ (c * (a + b * t))) t := by
  simp only [Real.rpow_def_of_pos hF]
  have h := ((((hasDerivAt_id' t).const_mul b).const_add a).const_mul c).mul_const (Real.log F)
  simp only [mul_comm (Real.log F)]
  convert h.exp using 1
  ring

/-- With one vanishing mode, the entire integrand has a constant logarithmic
slope. This proof also applies when the angle is constant. -/
theorem one_mode_deriv (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {W V L : 𝕜 → 𝕜} {t A rate μ n : 𝕜} (hA : A ≠ 0)
    (hW : HasDerivAt W (rate * W t) t) (hV : HasLogarithmicDerivativeAsLeftFactorAt V μ t)
    (hL : L =ᶠ[𝓝 t] fun v => A * V v) (hp : P.powDefined (L t) n) :
    HasDerivAt (fun v => W v * P.pow (L v) n) ((rate + n * μ) * (W t * P.pow (L t) n)) t := by
  have hLp := ((logDeriv_const_mul hV hA).congr hL).pow K hp (K₀.ne_zero _ _ hp)
  exact (hW.mul hLp.deriv).congr_deriv (by ring)

/-- An absent opposite mode makes the logarithmic slope constant, with
no restriction on the angle slope. The written source determines the domain. -/
theorem sum_single_mode_deriv (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    (C : TrigAndExpLaws I) {W L : 𝕜 → 𝕜} {t A rate μ d n : 𝕜}
    (hW : HasDerivAt W (rate * W t) t) (hL : ∀ v, L v = A * I.exp (d + μ * v))
    (hp : P.powDefined (L t) n) :
    HasDerivAt (fun v => W v * P.pow (L v) n) ((rate + n * μ) * (W t * P.pow (L t) n)) t := by
  have hA : A ≠ 0 := by
    have h := K.ne_zero _ _ hp
    rw [hL] at h
    exact left_ne_zero_of_mul h
  have hd : HasDerivAt (fun v => d + μ * v) μ t := by
    simpa using ((hasDerivAt_id' t).const_mul μ).const_add d
  have hV : HasLogarithmicDerivativeAsLeftFactorAt (fun v => I.exp (d + μ * v)) μ t :=
    ⟨C.exp_ne _, ((C.exp _).comp t hd).congr_deriv (mul_comm _ _)⟩
  exact one_mode_deriv K K₀ hA hW hV (.of_forall hL) hp

/-- Elementary integration of a density of constant nonzero slope. -/
theorem constant_slope_antiderivative {Y : 𝕜 → 𝕜} {t r : 𝕜}
    (hY : HasDerivAt Y (r * Y t) t) (hr : r ≠ 0) :
    HasDerivAt (fun v => Y v / r) (Y t) t := by
  exact (hY.div_const r).congr_deriv (mul_div_cancel_left₀ _ hr)

/-- The zero-rate case uses `x` rather than a rate denominator. -/
theorem zero_slope_antiderivative {Y : 𝕜 → 𝕜} {t : 𝕜} (hY : HasDerivAt Y 0 t) :
    HasDerivAt (fun v => v * Y v) (Y t) t := by
  simpa using (hasDerivAt_id' t).fun_mul hY

/-- Rubi's written form keeps the locally constant quotient separate from the primitive
of the normalized integrand. The exponential factor never vanishes. -/
def sumWrittenPrimitive (P : PowerExtension I) (G : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜)
    (W L u z : 𝕜 → 𝕜) (n β e v : 𝕜) : 𝕜 :=
  (P.pow (L v) n / (I.exp (n * u v) * P.pow (1 - z v) n)) *
    (W v * I.exp (n * u v) * (β * (-2 * e))⁻¹ * G (-n) β (β + 1) (z v))

theorem sumWrittenPrimitive_eq (C : TrigAndExpLaws I) (W L u z : 𝕜 → 𝕜) (n β e : 𝕜) :
    sumWrittenPrimitive P G W L u z n β e = sumPrimitive P G W L z n β e := by
  funext v
  simp only [sumWrittenPrimitive, sumPrimitive, div_eq_mul_inv, mul_inv_rev]
  have h := C.exp_ne (n * u v)
  field_simp [h]

/-- Either mode has the same primitive, with the indicated sign in all parameters. -/
theorem signed_sum_antiderivative (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    (C : TrigAndExpLaws I) (H : Hypergeometric2F1DerivativeLaws I P G Off)
    {W L : 𝕜 → 𝕜} {g f s d e n rate β t : 𝕜} (hs : s = 1 ∨ s = -1)
    (hA : (g + s * f) * (2 : 𝕜)⁻¹ ≠ 0) (he : s * e ≠ 0)
    (hβ : ¬IsNonpositiveInteger β) (hr : β * (-2 * (s * e)) = rate + n * (s * e))
    (hW : HasDerivAt W (rate * W t) t)
    (hL : ∀ v, L v = ((g + f) * (2 : 𝕜)⁻¹) * I.exp (d + e * v) + ((g - f) * (2 : 𝕜)⁻¹) * I.exp (-(d + e * v)))
    (z : 𝕜 → 𝕜) (hz : z = fun v => sumArgument I ((g + s * f) * (2 : 𝕜)⁻¹)
      ((g - s * f) * (2 : 𝕜)⁻¹) (s * d + s * e * v))
    (hp : P.powDefined (L t) n) (hq : P.powDefined (1 - z t) n)
    (hc : Off (z t) ∨ IsNonpositiveInteger (-n)) :
    HasDerivAt (sumPrimitive P G W L z n β (s * e)) (W t * P.pow (L t) n) t := by
  subst z
  apply sum_antiderivative K K₀ C H hA he hβ hr hW _ hp hq hc
  intro v
  rw [hL]
  rcases hs with rfl | rfl
  · simp
  · simp [sub_eq_add_neg, neg_add, add_comm]

/-- In the matched hyperbolic rule the weight has the same affine exponent
as the angle. Neither sign has a Gauss parameter pole at noninteger order. -/
theorem matched_hyperbolic_sum_antiderivative [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P) (C : TrigAndExpLaws I)
    (H : Hypergeometric2F1DerivativeLaws I P G Off) {a b f g n s t : 𝕜}
    (hb : b ≠ 0) (hs : s = 1 ∨ s = -1) (hn : ∀ j : ℤ, n ≠ j) :
    let A := (g + s * f) * (2 : 𝕜)⁻¹
    let B := (g - s * f) * (2 : 𝕜)⁻¹
    let β := -(n + s) / 2
    let u := fun v => s * a + (s * b) * v
    let z := fun v => sumArgument I A B (u v)
    let W := fun v => I.exp (a + b * v)
    let L := fun v => g * I.fn .cosh (a + b * v) + f * I.fn .sinh (a + b * v)
    A ≠ 0 → P.powDefined (L t) n → P.powDefined (1 - z t) n →
    (Off (z t) ∨ IsNonpositiveInteger (-n)) →
    HasDerivAt (sumWrittenPrimitive P G W L u z n β (s * b)) (W t * P.pow (L t) n) t := by
  intro A B β u z W L hA hp hq hc
  have hs₀ : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hβ : ¬IsNonpositiveInteger β := by
    rintro ⟨j, hj⟩
    have hj' : -(n + s) / 2 = -(j : 𝕜) := hj
    rcases hs with rfl | rfl
    · apply hn (2 * (j : ℤ) - 1)
      push_cast
      linear_combination -2 * hj'
    · apply hn (2 * (j : ℤ) + 1)
      push_cast
      linear_combination -2 * hj'
  have hr : β * (-2 * (s * b)) = b + n * (s * b) := by
    dsimp only [β]
    rcases hs with rfl | rfl <;> ring
  have hab : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have hW : HasDerivAt W (b * W t) t := ((C.exp _).comp t hab).congr_deriv (mul_comm _ _)
  rw [sumWrittenPrimitive_eq C]
  exact signed_sum_antiderivative K K₀ C H hs hA (mul_ne_zero hs₀ hb) hβ hr hW
    (fun v => hyperbolic_sum_modes C g f (a + b * v)) _ rfl hp hq hc

end OSR.RubiExtension.Exponentials
