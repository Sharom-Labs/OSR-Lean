module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter07.QuadraticOverXParts

/-! # Monomial reduction over an unfactored quadratic radical -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The monomial base is kept intact when its exponent is shifted. -/
abbrev monomialWeight (m : Expr) : Expr := .pow (.app2 .mul (.var "f") (.var "x")) m

/-- The radical is not split into a coefficient and an inverse-angle kernel. -/
abbrev quadraticRadical : Expr :=
  .app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)

/-- The result of moving the derivative off the quadratic radical. -/
abbrev monomialRadicalPartsResult (u : UnaryOperation) (p : Expr) : Expr :=
  let f := .var "f"
  let m := .var "m"
  let scale := .app2 .mul f (.pow (.app2 .mul (.var "e") m) (.int (-1)))
  let k := .app2 .mul (.app2 .mul (.var "b") (.var "c")) p
  let boundary := .app2 .mul (.app2 .mul (monomialWeight (.app2 .sub m (.int 1))) quadraticRadical)
    (.pow (affineInverseAngle u) p)
  let shift := .app2 .mul (.app2 .mul f (.app2 .sub m (.int 1))) (.var "d")
  .app2 .mul scale (.app2 .sub (.app2 .sub boundary (.app2 .mul k (.var "I1")))
    (.app2 .mul shift (.var "I2")))

/-- Only integer shifts of the monomial exponent and the radical's defining square
identity are used. The inverse-angle derivative enters as an arbitrary kernel. -/
theorem monomial_radical_parts (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    {d e f m t k l : 𝕜} {W A B : 𝕜 → 𝕜} (hem : e * m ≠ 0)
    (hM : P.powDefined (f * t) m) (hR : I.rootDefined (d + e * t ^ 2) 2)
    (hR0 : I.root (d + e * t ^ 2) 2 ≠ 0) (hW : HasDerivAt W (k * l) t)
    (hA : HasDerivAt A (P.pow (f * t) (m - 1) * I.root (d + e * t ^ 2) 2 * l) t)
    (hB : HasDerivAt B (P.pow (f * t) (m - 2) * W t * (I.root (d + e * t ^ 2) 2)⁻¹) t) :
    HasDerivAt (fun x => (f * (e * m)⁻¹) *
      (P.pow (f * x) (m - 1) * I.root (d + e * x ^ 2) 2 * W x - k * A x -
        (f * (m - 1) * d) * B x)) (P.pow (f * t) m * W t * (I.root (d + e * t ^ 2) 2)⁻¹) t := by
  have hMt := K.ne_zero _ _ hM
  obtain ⟨hf, ht⟩ := mul_ne_zero_iff.mp hMt
  obtain ⟨he, hm⟩ := mul_ne_zero_iff.mp hem
  have hQ := ic.radicand_ne_zero_of_root_ne_zero hR hR0
  have dq : HasDerivAt (fun x => d + e * x ^ 2) (2 * e * t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul e).const_add d using 1 <;> ring
  have dr := (ic.root _ hR hQ).comp t dq
  have dx := K.hasDerivAt_comp (f := fun x => f * x) (K.defined_sub_one hM) ((hasDerivAt_id' t).const_mul f)
  have h := (dx.fun_mul dr).fun_mul hW
  refine (((h.fun_sub (hA.const_mul k)).fun_sub (hB.const_mul _)).const_mul _).congr_deriv ?_
  have hs := ic.root_sq _ hR
  rw [show m - 1 - 1 = m - 2 by ring, K.pow_eq_sub_two_mul m hMt]
  rw [K.pow_eq_sub_one_mul (m - 1) hMt, show m - 1 - 1 = m - 2 by ring]
  simp only [Function.comp_apply, mul_one]
  generalize P.pow (f * t) (m - 2) = X
  generalize I.root (d + e * t ^ 2) 2 = R at *
  field_simp
  rw [hs]
  ring

end OSR.Rubi
