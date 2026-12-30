module

public import OSR.Toolkit.RepeatedQuadraticOrderShift
import OSR.Toolkit.LogarithmicDerivative

@[expose] public section

/-! # Rational residuals at a repeated quadratic root

On a regular square-root chart, the quotient of the slope of the quadratic
by its square root is locally constant at zero discriminant. Keeping this
quotient as a factor preserves the chosen square root and leaves a rational
integrand with no new zero or cut in its domain.
-/

namespace OSR.Toolkit.RepeatedQuadraticRadical

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.CenteredPowerPrimitive (v z mul quad affine)
open OSR.Toolkit.RepeatedQuadraticOrderShift (slope slope_ne_zero)
open OSR.Toolkit.AffineQuadraticResonance (quadraticValue quadraticSlope discriminant)

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- No power-product identity is used: the selected root keeps its original value. -/
theorem slope_over_root_derivative (L : InterpretationLaws I P) {a b c t : 𝕜}
    (hr : I.rootDefined (quadraticValue a b c t) 2) (hq : quadraticValue a b c t ≠ 0)
    (hd : b^2 - 4*a*c = 0) :
    HasDerivAt (fun x => quadraticSlope b c x / I.root (quadraticValue a b c x) 2) 0 t := by
  let Q := quadraticValue a b c
  let S := quadraticSlope b c
  let R := fun x => I.root (Q x) 2
  have hQ : HasDerivAt Q (S t) t := hasDerivAt_trinomial a b c t
  have hS : HasDerivAt S (2*c) t := by
    simpa [S, quadraticSlope] using ((hasDerivAt_id t).const_mul (2*c)).const_add b
  have hR := (HasLogarithmicDerivativeAsLeftFactorAt.of_hasDerivAt hq hQ).root L hr
  have hsq : S t ^ 2 = 4*c*Q t := by
    dsimp [S, Q, quadraticSlope, quadraticValue]
    linear_combination hd
  refine (hS.div hR.deriv hR.ne_zero).congr_deriv ?_
  change (2*c*R t - S t * ((2 : 𝕜)⁻¹ * (S t * (Q t)⁻¹) * R t)) / R t ^ 2 = 0
  have hr0 : R t ≠ 0 := hR.ne_zero
  have hq0 : Q t ≠ 0 := hq
  apply div_eq_zero_iff.mpr
  left
  rw [show S t * ((2 : 𝕜)⁻¹ * (S t * (Q t)⁻¹) * R t) =
    (S t)^2 * ((2 : 𝕜)⁻¹ * (Q t)⁻¹ * R t) by ring, hsq]
  generalize Q t = q at hq0 ⊢
  field_simp [hq0]
  ring

abbrev inv (e : Expr) := Expr.pow e (z (-1))
abbrev root := Expr.app2 .root quad (z 2)
abbrev add_weight (e : Expr) (affineWeight : Bool) := if affineWeight then mul affine e else e
abbrev source (affineWeight : Bool) := mul (z 1) (inv (add_weight root affineWeight))
abbrev coefficient := mul slope (inv root)
abbrev result := mul coefficient (v "I1")
abbrev residual (affineWeight : Bool) := inv (add_weight slope affineWeight)
abbrev conditions : List Condition := [.eq discriminant (z 0), .ne (v "c") (z 0)]

/-- Replace the inverse square root by the inverse slope with a locally constant coefficient. -/
theorem rational_reduction (L : InterpretationLaws I P) (affineWeight : Bool) :
    ReductionHoldsForAllExponents I P "x" conditions (source affineWeight) result
      [("I1", residual affineWeight)] := by
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hs => ?_
  have hG := hs.self_of_nhds
  have hh : env "b"^2 + -(4*env "a"*env "c") = 0 ∧ env "c" ≠ 0 := by
    simpa [conditions, AllConditionsHold, ConditionHolds, TermIsDefined, Expr.closed, exprValue] using hc
  have hd : env "b"^2 - 4*env "a"*env "c" = 0 := by simpa [sub_eq_add_neg] using hh.1
  let Q := quadraticValue (env "a") (env "b") (env "c")
  let S := quadraticSlope (env "b") (env "c")
  let R := fun x => I.root (Q x) 2
  have hR : I.rootDefined (Q t) 2 := by
    cases affineWeight <;> simp [source, add_weight, inv, root, TermIsDefined, exprValue, Expr.closed,
      Function.update, Q, quadraticValue] at hG ⊢ <;> exact hG.1
  have hProd : (if affineWeight then (env "d" + env "e" * t) * R t else R t) ≠ 0 := by
    cases affineWeight <;> simp [source, add_weight, inv, root, TermIsDefined, exprValue, Expr.closed,
      Function.update, Q, R, quadraticValue] at hG ⊢ <;> exact hG.2
  have hR0 : R t ≠ 0 := by
    intro hz
    cases affineWeight <;> simp [hz] at hProd
  have hQ0 : Q t ≠ 0 := by rw [← L.root_sq _ hR]; exact pow_ne_zero _ hR0
  have hS0 : S t ≠ 0 := slope_ne_zero hh.2 hd hQ0
  have hA : affineWeight = true → env "d" + env "e" * t ≠ 0 := by
    rintro rfl h0
    exact hProd (by simp [h0])
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases affineWeight <;> simp [residual, inv, add_weight, AllIntegrandsDefined, TermIsDefined, exprValue,
      Expr.closed, Function.update, ← show S t = env "b" + 2*env "c"*t from rfl, hS0, hA]
  · simpa [coefficient, root, TermIsDefined, exprValue, Expr.closed, Function.update, Q, R, quadraticValue] using And.intro hR hR0
  · simpa [coefficient, div_eq_mul_inv, root, exprValue, Function.update, quadraticValue, quadraticSlope, Q] using
      slope_over_root_derivative L hR hQ0 hd
  · have hR0' : I.root (Q t) 2 ≠ 0 := hR0
    have hn : env "b" + env "c" * 2 * t ≠ 0 := by
      simpa [S, quadraticSlope, mul_assoc, mul_left_comm] using hS0
    cases affineWeight
    · simp [source, residual, coefficient, inv, root, add_weight, exprValue, Function.update,
        ← show Q t = env "a" + env "b"*t + env "c"*t^2 from rfl, mul_inv_rev, mul_assoc, mul_left_comm]
      field_simp [hR0', hn, mul_assoc]
    · have ha : env "d" + t * env "e" ≠ 0 := by simpa [mul_comm] using hA rfl
      simp [source, residual, coefficient, inv, root, add_weight, exprValue, Function.update,
        ← show Q t = env "a" + env "b"*t + env "c"*t^2 from rfl, mul_inv_rev, mul_assoc, mul_left_comm]
      field_simp [hR0', hn, ha, mul_assoc]

end OSR.Toolkit.RepeatedQuadraticRadical
