module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.FactorSlope

/-! # Phase-preserving linear factor transfer for inverse trigonometric integrands. -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

/-- The phase-preserving factor for the arcsin rewrites has derivative zero.
The powers of the two linear bases and of the quadratic are taken separately. -/
theorem arcsin_linear_product_factor (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I)
    {d e f g c q t : K} (h1 : e * f + d * g = 0) (h2 : e ^ 2 = c ^ 2 * d ^ 2)
    (hf : I.fnDefined .arcsin (c * t)) (hU : P.powDefined (d + e * t) q)
    (hV : P.powDefined (f + g * t) q) :
    P.powDefined (1 + -1 * c ^ 2 * t ^ 2) q ∧
    HasDerivAt (fun v => P.pow (d + e * v) q * P.pow (f + g * v) q *
      (P.pow (1 + -1 * c ^ 2 * v ^ 2) q)⁻¹) 0 t := by
  have U0 := L.pow.ne_zero _ _ hU
  have V0 := L.pow.ne_zero _ _ hV
  have d0 : d ≠ 0 := fun h => U0 (by
    have e0 : e = 0 := by simpa [h] using h2
    rw [h, e0]
    ring)
  have hr := ic.arcsin_root _ hf
  rw [show 1 - (c * t) ^ 2 = 1 + -1 * c ^ 2 * t ^ 2 by ring] at hr
  have hp : d ^ 2 * (1 + -1 * c ^ 2 * t ^ 2) = (d + e * t) * (d - e * t) := by
    linear_combination t ^ 2 * h2
  have he : d * (f + g * t) = f * (d - e * t) := by linear_combination t * h1
  have Z0 : 1 + -1 * c ^ 2 * t ^ 2 ≠ 0 := by
    intro hz
    have hv : d - e * t = 0 := (mul_eq_zero.1 (by rw [← hp, hz, mul_zero])).resolve_left U0
    exact (mul_ne_zero d0 V0) (by rw [he, hv, mul_zero])
  have hZ := L.root_pow _ q hr Z0
  have sU : HasLogarithmicDerivativeAt (fun v => d + e * v) (e * (d + e * t)⁻¹) t :=
    .of_deriv (by simpa using ((hasDerivAt_id' t).const_mul e).const_add d) U0
  have sV : HasLogarithmicDerivativeAt (fun v => f + g * v) (g * (f + g * t)⁻¹) t :=
    .of_deriv (by simpa using ((hasDerivAt_id' t).const_mul g).const_add f) V0
  have sZ : HasLogarithmicDerivativeAt (fun v => 1 + -1 * c ^ 2 * v ^ 2) (-2 * c ^ 2 * t * (1 + -1 * c ^ 2 * t ^ 2)⁻¹) t :=
    .of_deriv ((((hasDerivAt_pow 2 t).const_mul (-1 * c ^ 2)).const_add 1).congr_deriv (by push_cast; ring)) Z0
  have key : (e * (f + g * t) + g * (d + e * t)) * (1 + -1 * c ^ 2 * t ^ 2) -
      -2 * c ^ 2 * t * ((d + e * t) * (f + g * t)) = 0 := by
    refine (mul_eq_zero.1 (?_ : d * _ = 0)).resolve_left d0
    linear_combination (d * (1 + c ^ 2 * t ^ 2) + 2 * t * e) * h1 - 2 * t * f * h2
  have slope : e * (d + e * t)⁻¹ + g * (f + g * t)⁻¹ + -(-2 * c ^ 2 * t * (1 + -1 * c ^ 2 * t ^ 2)⁻¹) = 0 := by
    generalize (d + e * t) = u at *
    generalize (f + g * t) = v at *
    generalize (1 + -1 * c ^ 2 * t ^ 2) = z at *
    field_simp
    linear_combination key
  exact ⟨hZ, (((sU.pow L hU).mul (sV.pow L hV)).mul (sZ.pow L hZ).inv).hasDerivAt_zero
    (by linear_combination q * slope)⟩

end OSR.Toolkit
