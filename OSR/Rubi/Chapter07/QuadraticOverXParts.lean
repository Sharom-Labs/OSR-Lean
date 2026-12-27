module

public import OSR.FractionalPower.Toolkit

/-! # Integration by parts without factoring the quadratic power -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The quadratic power in the reduction, with its base left intact. -/
abbrev quadraticWeightPower (p : Expr) : Expr :=
  .pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) p

/-- An affine function of the inverse angle. -/
abbrev affineInverseAngle (u : UnaryOperation) : Expr :=
  .app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 u (.app2 .mul (.var "c") (.var "x"))))

/-- The result expression shared by the two unfactored integration-by-parts rules. -/
abbrev quadraticOverXPartsResult (u : UnaryOperation) : Expr :=
  let scale := .pow (.app2 .mul (.int 2) (.var "p")) (.int (-1))
  .app2 .add (.app2 .sub (.app2 .mul scale (.app2 .mul (quadraticWeightPower (.var "p")) (affineInverseAngle u)))
    (.app2 .mul (.app2 .mul scale (.app2 .mul (.var "b") (.var "c"))) (.var "I1")))
    (.app2 .mul (.var "d") (.var "I2"))

/-- Differentiating the boundary term cancels the inverse-angle derivative, leaving
`(d + e*x²) ^ p` divided by `x` after the integer shift. -/
theorem quadratic_over_x_parts (K : PowerDerivativeLaws I P)
    {d e p t k r : 𝕜} {W A B : 𝕜 → 𝕜} (hp : p ≠ 0) (ht : t ≠ 0)
    (hQ : P.powDefined (d + e * t ^ 2) p) (hW : HasDerivAt W (k * r) t)
    (hA : HasDerivAt A (P.pow (d + e * t ^ 2) p * r) t)
    (hB : HasDerivAt B (P.pow (d + e * t ^ 2) (p - 1) * W t * t⁻¹) t) :
    HasDerivAt (fun x => (2 * p)⁻¹ * (P.pow (d + e * x ^ 2) p * W x) -
      ((2 * p)⁻¹ * k) * A x + d * B x) (P.pow (d + e * t ^ 2) p * W t * t⁻¹) t := by
  have dq : HasDerivAt (fun x => d + e * x ^ 2) (2 * e * t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul e).const_add d using 1 <;> ring
  have h := ((K.hasDerivAt_comp (f := fun x => d + e * x ^ 2) hQ dq).fun_mul hW).const_mul ((2 * p)⁻¹)
  refine ((h.fun_sub (hA.const_mul _)).fun_add (hB.const_mul _)).congr_deriv ?_
  have hshift : P.pow (d + e * t ^ 2) p = P.pow (d + e * t ^ 2) (p - 1) * (d + e * t ^ 2) := by
    rw [← K.pow_add_one _ (K.ne_zero _ _ hQ), sub_add_cancel]
  rw [hshift]
  field_simp
  ring

end OSR.Rubi
