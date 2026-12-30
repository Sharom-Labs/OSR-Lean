module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Tangent change of coordinates for an affine phase -/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower

/-- The Jacobian of the tangent is the reciprocal square of the cosine. -/
theorem tangent_jacobian {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) (u : 𝕜) (h : I.tanDefined u) :
    1 + I.tan u ^ 2 = (I.cos u ^ 2)⁻¹ := by
  have hc := L.fn.tan_ne _ h
  rw [L.fn.tan_eq]
  field_simp
  linear_combination L.fn.sq u

/-- The tangent of the affine phase `e + f x`. -/
def tangentCoordinate : Expr :=
  .app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))

/-- Pull back the rational Jacobian by the tangent, leaving the two power bases intact. -/
def tangentChart (R : CalculusRule) (B : Expr) : CalculusRule :=
  { R with
    id := R.id ++ "TangentCoordinate"
    legacyId := none
    shape := .antiderivSubst
    conditions := [.ne (.var "f") (.int 0)]
    result := .app2 .mul (.pow (.var "f") (.int (-1))) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.app2 .add (.int 1) (.pow (.var "x") (.int 2))) (.int (-1))) B)]
    substs := [("I1", tangentCoordinate)] }

end OSR.Toolkit
