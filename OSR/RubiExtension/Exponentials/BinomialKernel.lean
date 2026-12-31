module

public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.LogarithmicDerivative

@[expose] public section

/-! # The exponential binomial primitive without splitting powers -/

namespace OSR.RubiExtension.Exponentials

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- Multiplying by a nonzero constant changes no logarithmic derivative. -/
theorem logDeriv_const_mul {f : 𝕜 → 𝕜} {l t a : 𝕜}
    (hf : HasLogarithmicDerivativeAsLeftFactorAt f l t) (ha : a ≠ 0) :
    HasLogarithmicDerivativeAsLeftFactorAt (fun v => a * f v) l t :=
  ⟨mul_ne_zero ha hf.ne_zero, (hf.deriv.const_mul a).congr_deriv (by ring)⟩

/-- When `L = A V (1-z)` with `V' = μ V` and `z' = ρ z`, the logarithmic
slope of `L^n / (1-z)^n` is `n μ`, even if the written powers cannot be split. -/
theorem quotient_logDeriv (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {V L z : 𝕜 → 𝕜} {t A μ ρ n : 𝕜} (hA : A ≠ 0)
    (hV : HasLogarithmicDerivativeAsLeftFactorAt V μ t)
    (hz : HasDerivAt z (ρ * z t) t)
    (hL : L =ᶠ[𝓝 t] fun v => A * (V v * (1 - z v)))
    (hLp : P.powDefined (L t) n) (hDp : P.powDefined (1 - z t) n) :
    HasLogarithmicDerivativeAsLeftFactorAt
      (fun v => P.pow (L v) n * (P.pow (1 - z v) n)⁻¹) (n * μ) t := by
  have hD := HasLogarithmicDerivativeAsLeftFactorAt.of_hasDerivAt (f := fun v => 1 - z v)
    (K.ne_zero _ _ hDp) (hz.const_sub 1)
  have hLp' := ((logDeriv_const_mul (hV.mul hD) hA).congr hL).pow K hLp (K₀.ne_zero _ _ hLp)
  have hDp' := hD.pow K hDp (K₀.ne_zero _ _ hDp)
  convert hLp'.mul hDp'.inv using 1; ring

/-- Gauss terminal for a normalized source. The factor `Y` contains the weight and
the quotient of all original powers by the normalized binomial power. -/
theorem gauss_of_normalized_density (H : Hypergeometric2F1DerivativeLaws I P G Off)
    {Y z : 𝕜 → 𝕜} {t ρ β n : 𝕜}
    (hρ : ρ ≠ 0) (hβ : ¬IsNonpositiveInteger β)
    (hY : HasDerivAt Y (β * ρ * Y t) t) (hz : HasDerivAt z (ρ * z t) t)
    (hc : Off (z t) ∨ IsNonpositiveInteger (-n)) :
    HasDerivAt (fun v => Y v * (β * ρ)⁻¹ * G (-n) β (β + 1) (z v)) (Y t * P.pow (1 - z t) n) t := by
  obtain ⟨g', hg, he⟩ := H.deriv (-n) β (z t) hβ hc
  rw [neg_neg] at he
  have hβ0 : β ≠ 0 := fun hz => hβ ⟨0, by simp [hz]⟩
  refine ((hY.mul_const (β * ρ)⁻¹).mul (hg.comp t hz)).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  linear_combination Y t * he

/-- Equal orders on two written powers need not be combined as principal powers.
The product of the powers has order `n` times the logarithmic slope of the product
of their bases. The product of the bases itself need not admit a power of order `n`. -/
theorem logDeriv_two_equal_powers (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {U V L : 𝕜 → 𝕜} {t μ n : 𝕜}
    {u' v' : 𝕜} (hu : HasDerivAt U u' t) (hv : HasDerivAt V v' t)
    (hL : (fun x => U x * V x) =ᶠ[𝓝 t] L)
    (hμ : HasLogarithmicDerivativeAsLeftFactorAt L μ t)
    (hU : P.powDefined (U t) n) (hV : P.powDefined (V t) n) :
    HasLogarithmicDerivativeAsLeftFactorAt (fun v => P.pow (U v) n * P.pow (V v) n) (n * μ) t := by
  have hU₀ := K.ne_zero _ _ hU
  have hV₀ := K.ne_zero _ _ hV
  have h₁ := HasLogarithmicDerivativeAsLeftFactorAt.of_hasDerivAt hU₀ hu
  have h₂ := HasLogarithmicDerivativeAsLeftFactorAt.of_hasDerivAt hV₀ hv
  have heq : u' * (U t)⁻¹ + v' * (V t)⁻¹ = μ := by
    have hd := ((h₁.mul h₂).congr hL.symm).deriv.unique hμ.deriv
    exact (mul_right_cancel₀ hμ.ne_zero hd)
  convert (h₁.pow K hU (K₀.ne_zero _ _ hU)).mul (h₂.pow K hV (K₀.ne_zero _ _ hV)) using 1
  rw [← heq]
  ring

/-- Closed form for one binomial. `β ρ = λ + n μ` is the normalized rate.
The cut hypothesis is the domain of the Gauss head, including terminating series. -/
theorem binomial_antiderivative (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P G Off)
    {W V L z : 𝕜 → 𝕜} {t A rate μ ρ β n : 𝕜}
    (hA : A ≠ 0) (hρ : ρ ≠ 0) (hβ : ¬IsNonpositiveInteger β) (hr : β * ρ = rate + n * μ)
    (hW : HasDerivAt W (rate * W t) t)
    (hV : HasLogarithmicDerivativeAsLeftFactorAt V μ t)
    (hz : HasDerivAt z (ρ * z t) t)
    (hL : L =ᶠ[𝓝 t] fun v => A * (V v * (1 - z v)))
    (hLp : P.powDefined (L t) n) (hDp : P.powDefined (1 - z t) n)
    (hcut : Off (z t) ∨ IsNonpositiveInteger (-n)) :
    HasDerivAt (fun v => (W v * (P.pow (L v) n * (P.pow (1 - z v) n)⁻¹)) *
      (β * ρ)⁻¹ * G (-n) β (β + 1) (z v)) (W t * P.pow (L t) n) t := by
  let Q := fun v => P.pow (L v) n * (P.pow (1 - z v) n)⁻¹
  have hQ := quotient_logDeriv K K₀ hA hV hz hL hLp hDp
  change HasLogarithmicDerivativeAsLeftFactorAt Q (n * μ) t at hQ
  have hY : HasDerivAt (fun v => W v * Q v) (β * ρ * (W t * Q t)) t :=
    (hW.mul hQ.deriv).congr_deriv (by rw [hr]; ring)
  have hD := K₀.ne_zero _ _ hDp
  convert gauss_of_normalized_density H hρ hβ hY hz hcut using 1
  simp only [Q]
  field_simp

/-- One binomial also suffices for two equal orders, without ever taking a
power of the product of the two source bases. For `sin(u) cos(u)` or
`sinh(u) cosh(u)`, the product supplied in `hsplit` is a doubled angle. -/
theorem two_equal_powers_antiderivative (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P G Off)
    {W U V M z : 𝕜 → 𝕜} {t A rate μ ρ β n u' v' : 𝕜}
    (hA : A ≠ 0) (hρ : ρ ≠ 0) (hβ : ¬IsNonpositiveInteger β) (hr : β * ρ = rate + n * μ)
    (hW : HasDerivAt W (rate * W t) t)
    (hU : HasDerivAt U u' t) (hV : HasDerivAt V v' t)
    (hM : HasLogarithmicDerivativeAsLeftFactorAt M μ t)
    (hz : HasDerivAt z (ρ * z t) t)
    (hsplit : (fun x => U x * V x) =ᶠ[𝓝 t] fun x => A * (M x * (1 - z x)))
    (hUp : P.powDefined (U t) n) (hVp : P.powDefined (V t) n)
    (hDp : P.powDefined (1 - z t) n) (hc : Off (z t) ∨ IsNonpositiveInteger (-n)) :
    HasDerivAt (fun x => (W x * (P.pow (U x) n * P.pow (V x) n * (P.pow (1 - z x) n)⁻¹)) *
      (β * ρ)⁻¹ * G (-n) β (β + 1) (z x)) (W t * (P.pow (U t) n * P.pow (V t) n)) t := by
  have hD := HasLogarithmicDerivativeAsLeftFactorAt.of_hasDerivAt (f := fun v => 1 - z v)
    (K.ne_zero _ _ hDp) (hz.const_sub 1)
  have hUV := logDeriv_two_equal_powers K K₀ hU hV hsplit (logDeriv_const_mul (hM.mul hD) hA) hUp hVp
  have hDpow := hD.pow K hDp (K₀.ne_zero _ _ hDp)
  let Q := fun x => P.pow (U x) n * P.pow (V x) n * (P.pow (1 - z x) n)⁻¹
  have hQ : HasLogarithmicDerivativeAsLeftFactorAt Q (n * μ) t := by
    convert hUV.mul hDpow.inv using 1
    ring
  have hY : HasDerivAt (fun x => W x * Q x) (β * ρ * (W t * Q t)) t :=
    (hW.mul hQ.deriv).congr_deriv (by rw [hr]; ring)
  have hD₀ := K₀.ne_zero _ _ hDp
  convert gauss_of_normalized_density H hρ hβ hY hz hc using 1
  simp only [Q]
  field_simp

/-- The normalized rate equals the argument rate. Here the binomial is integrated
by a single power rather than by the Gauss head. Unlike Gauss, this formula can
use a negative normalized base at a negative integer order. -/
theorem binomial_rate_eq_argument_rate (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    {W V L z : 𝕜 → 𝕜} {t A rate μ ρ n : 𝕜}
    (hA : A ≠ 0) (hρ : ρ ≠ 0) (hn : n + 1 ≠ 0) (hr : ρ = rate + n * μ)
    (hW : HasDerivAt W (rate * W t) t)
    (hV : HasLogarithmicDerivativeAsLeftFactorAt V μ t)
    (hz : HasDerivAt z (ρ * z t) t) (hz₀ : z t ≠ 0)
    (hL : L =ᶠ[𝓝 t] fun v => A * (V v * (1 - z v)))
    (hLp : P.powDefined (L t) n) (hDp : P.powDefined (1 - z t) n) :
    HasDerivAt (fun v => -(W v * (P.pow (L v) n * (P.pow (1 - z v) n)⁻¹) * (z v)⁻¹) *
      (ρ * (n + 1))⁻¹ * P.pow (1 - z v) (n + 1)) (W t * P.pow (L t) n) t := by
  let Q := fun v => P.pow (L v) n * (P.pow (1 - z v) n)⁻¹
  have hQ := quotient_logDeriv K K₀ hA hV hz hL hLp hDp
  change HasLogarithmicDerivativeAsLeftFactorAt Q (n * μ) t at hQ
  have hY : HasDerivAt (fun v => W v * Q v) (ρ * (W t * Q t)) t :=
    (hW.mul hQ.deriv).congr_deriv (by rw [hr]; ring)
  have hz' := (show HasLogarithmicDerivativeAsLeftFactorAt z ρ t from ⟨hz₀, hz⟩).inv
  have hC : HasDerivAt (fun v => W v * Q v * (z v)⁻¹) 0 t :=
    (hY.mul hz'.deriv).congr_deriv (by ring)
  have hDn : P.powDefined (1 - z t) (n + 1) := by simpa using K.shift_defined _ _ 1 hDp
  have hD' := ((K.deriv _ _ hDn).comp t (hz.const_sub 1))
  have hP0 := K₀.ne_zero _ _ hDp
  refine ((hC.neg.mul_const (ρ * (n + 1))⁻¹).mul hD').congr_deriv ?_
  simp only [Function.comp_apply, Q]
  rw [show n + 1 - 1 = n by ring]
  field_simp
  simp only [Pi.neg_apply, zero_mul, neg_zero, zero_add]
  field_simp

end OSR.RubiExtension.Exponentials
