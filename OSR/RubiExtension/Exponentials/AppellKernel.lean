module

public import OSR.Toolkit.AppellF1Calc
public import OSR.Toolkit.LogarithmicDerivative
import OSR.RubiExtension.Exponentials.BinomialKernel

@[expose] public section

namespace OSR.RubiExtension.Exponentials

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- The Appell terminal uses a single coordinate and two exact argument tests.
The multiplier `Y` already includes the original factors divided by both
normalized powers; the powers are not split across products. -/
theorem appell_of_normalized_density (H : AppellF1DerivativeLaws I P F Off)
    {Y z : 𝕜 → 𝕜} {t ρ β p q u v : 𝕜}
    (hρ : ρ ≠ 0) (hβ : ¬IsNonpositiveInteger β)
    (hY : HasDerivAt Y (β * ρ * Y t) t) (hz : HasDerivAt z (ρ * z t) t)
    (hu : Off (u * z t) ∨ IsNonpositiveInteger (-p))
    (hv : Off (v * z t) ∨ IsNonpositiveInteger (-q)) :
    HasDerivAt (fun x => Y x * (β * ρ)⁻¹ * F β (-p) (-q) (u * z x) (v * z x))
      (Y t * (P.pow (1 - u * z t) p * P.pow (1 - v * z t) q)) t := by
  obtain ⟨f', hf, he⟩ := H.deriv β (-p) (-q) u v (z t) hβ hu hv
  rw [neg_neg, neg_neg] at he
  have hβ₀ : β ≠ 0 := fun hz => hβ ⟨0, by simp [hz]⟩
  refine ((hY.mul_const (β * ρ)⁻¹).mul (hf.comp t hz)).congr_deriv ?_
  simp only [Function.comp_apply]
  generalize u * z t = U, v * z t = V at he ⊢
  field_simp
  linear_combination Y t * he

/-- Two different orders on bases sharing an exponential coordinate. Both
source powers remain intact in the quotient; only their logarithmic slopes
are distributed. -/
theorem two_binomials_antiderivative (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off)
    {W M S C z : 𝕜 → 𝕜} {t A B rate μ ρ β p q u v : 𝕜}
    (hA : A ≠ 0) (hB : B ≠ 0) (hρ : ρ ≠ 0) (hβ : ¬IsNonpositiveInteger β)
    (hr : β * ρ = rate + (p + q) * μ)
    (hW : HasDerivAt W (rate * W t) t) (hM : HasLogarithmicDerivativeAsLeftFactorAt M μ t)
    (hz : HasDerivAt z (ρ * z t) t)
    (hS : S =ᶠ[𝓝 t] fun x => A * (M x * (1 - u * z x)))
    (hC : C =ᶠ[𝓝 t] fun x => B * (M x * (1 - v * z x)))
    (hSp : P.powDefined (S t) p) (hCq : P.powDefined (C t) q)
    (hDp : P.powDefined (1 - u * z t) p) (hDq : P.powDefined (1 - v * z t) q)
    (hc₁ : Off (u * z t) ∨ IsNonpositiveInteger (-p)) (hc₂ : Off (v * z t) ∨ IsNonpositiveInteger (-q)) :
    HasDerivAt (fun x => (W x * ((P.pow (S x) p * (P.pow (1 - u * z x) p)⁻¹) *
      (P.pow (C x) q * (P.pow (1 - v * z x) q)⁻¹))) * (β * ρ)⁻¹ *
      F β (-p) (-q) (u * z x) (v * z x)) (W t * (P.pow (S t) p * P.pow (C t) q)) t := by
  have hzu : HasDerivAt (fun x => u * z x) (ρ * (u * z t)) t :=
    (hz.const_mul u).congr_deriv (by ring)
  have hzv : HasDerivAt (fun x => v * z x) (ρ * (v * z t)) t :=
    (hz.const_mul v).congr_deriv (by ring)
  have hP := quotient_logDeriv K K₀ hA hM hzu hS hSp hDp
  have hQ := quotient_logDeriv K K₀ hB hM hzv hC hCq hDq
  let Y := fun x => W x * ((P.pow (S x) p * (P.pow (1 - u * z x) p)⁻¹) *
      (P.pow (C x) q * (P.pow (1 - v * z x) q)⁻¹))
  have hY : HasDerivAt Y (β * ρ * Y t) t := by
    refine (hW.mul (hP.mul hQ).deriv).congr_deriv ?_
    rw [hr]
    dsimp only [Y]
    ring
  have hu := K₀.ne_zero _ _ hDp
  have hv := K₀.ne_zero _ _ hDq
  convert appell_of_normalized_density H hρ hβ hY hz hc₁ hc₂ using 1
  simp only [Y]
  generalize u * z t = U at hu ⊢
  generalize v * z t = V at hv ⊢
  field_simp

/-- For opposite root signs, use `z=exp(-2(d+e x))`. This is the common
terminal for the sine/cosine and hyperbolic sine/cosine products. -/
theorem appell_opposite_roots (K : PowerDerivativeLaws I P) (K₀ : PowerAlgebraLaws I P)
    (L : TrigAndExpLaws I) (H : AppellF1DerivativeLaws I P F Off)
    {W S C : 𝕜 → 𝕜} {t A B rate d e β p q : 𝕜}
    (hA : A ≠ 0) (hB : B ≠ 0) (he : -2 * e ≠ 0) (hβ : ¬IsNonpositiveInteger β)
    (hr : β * (-2 * e) = rate + (p + q) * e)
    (hW : HasDerivAt W (rate * W t) t)
    (hS : ∀ x, S x = A * (I.exp (d + e * x) - I.exp (-(d + e * x))))
    (hC : ∀ x, C x = B * (I.exp (d + e * x) + I.exp (-(d + e * x))))
    (hSp : P.powDefined (S t) p) (hCq : P.powDefined (C t) q) :
    let z := fun x => I.exp (-2 * (d + e * x))
    let X := fun x => I.exp ((p + q) * (d + e * x))
    P.powDefined (1 - z t) p → P.powDefined (1 + z t) q →
    (Off (z t) ∨ IsNonpositiveInteger (-p)) → (Off (-z t) ∨ IsNonpositiveInteger (-q)) →
    HasDerivAt (fun x => (P.pow (S x) p * P.pow (C x) q / (X x * P.pow (1 - z x) p * P.pow (1 + z x) q)) *
      (W x * X x / (β * (-2 * e)) * F β (-p) (-q) (z x) (-z x)))
      (W t * (P.pow (S t) p * P.pow (C t) q)) t := by
  intro z X hp hq hc₁ hc₂
  let M := fun x => I.exp (d + e * x)
  have hd : HasDerivAt (fun x => d + e * x) e t := by
    simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  have hM : HasLogarithmicDerivativeAsLeftFactorAt M e t :=
    ⟨L.exp_ne _, ((L.exp _).comp t hd).congr_deriv (mul_comm _ _)⟩
  have hz : HasDerivAt z ((-2 * e) * z t) t :=
    ((L.exp _).comp t (hd.const_mul (-2))).congr_deriv (mul_comm _ _)
  have hMz x : M x * z x = I.exp (-(d + e * x)) := by
    dsimp only [M, z]
    rw [← L.exp_add]
    congr 1
    ring
  have hS' : S =ᶠ[𝓝 t] fun x => A * (M x * (1 - (1 : 𝕜) * z x)) :=
    .of_forall fun x => by dsimp only; simp only [hS, one_mul, mul_sub, mul_one, hMz, M]
  have hC' : C =ᶠ[𝓝 t] fun x => B * (M x * (1 - (-1 : 𝕜) * z x)) :=
    .of_forall fun x => by dsimp only; simp only [hC, neg_one_mul, sub_neg_eq_add, mul_add, mul_one, hMz, M]
  have h := two_binomials_antiderivative K K₀ H hA hB he hβ hr hW hM hz hS' hC' hSp hCq
    (by simpa using hp) (by simpa using hq) (by simpa using hc₁) (by simpa using hc₂)
  simp only [one_mul, neg_one_mul, sub_neg_eq_add] at h
  convert h using 1
  funext x
  have hx : X x ≠ 0 := L.exp_ne _
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp [hx]

end OSR.RubiExtension.Exponentials
