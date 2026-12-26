module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import OSR.Core.Calculus
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.Semantics

@[expose] public section

/-! # Rational half-angle substitutions -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- Substitute `y = (cos(u/2) + sin(u/2)) / (cos(u/2) - sin(u/2))`, `u = e + f*x`.
The residual takes rational expressions for cosine and sine; it retains the input's
power bases instead of distributing powers across their factors. -/
def rationalHalfAngleRule (R : CalculusRule) (B : Expr → Expr → Expr) : CalculusRule :=
  let x := .var "x"
  let u := .app2 .mul (.pow (.int 2) (.int (-1))) (.app2 .add (.var "e") (.app2 .mul (.var "f") x))
  let s := .app1 .sin u
  let c := .app1 .cos u
  let y := .app2 .mul (.app2 .add c s) (.pow (.app2 .add c (.app1 .neg s)) (.int (-1)))
  let invQ := .pow (.app2 .add (.int 1) (.pow x (.int 2))) (.int (-1))
  let cos := .app2 .mul (.app2 .mul (.int 2) x) invQ
  let sin := .app2 .mul (.app2 .add (.pow x (.int 2)) (.int (-1))) invQ
  let k := .app2 .mul (.int 2) (.pow (.var "f") (.int (-1)))
  { R with
    id := R.id ++ "HalfAngleForm"
    shape := .antiderivSubst
    conditions := [.ne (.var "f") (.int 0)]
    result := .app2 .mul k (.var "I1")
    integrals := [("I1", .app2 .mul invQ (B cos sin))]
    substs := [("I1", y)]
    description := "Rational half-angle substitution preserving original power bases" }

/-- The two rational trig values and the nonzero Jacobian of the chart, wherever `cos u ≠ 0`. -/
theorem rational_half_angle_values {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (s c f : 𝕜) (hsc : s^2+c^2=1) (h : c^2-s^2 ≠ 0) (hf : f ≠ 0) :
    let A := c+s
    let B := c+-s
    let Y := A*B⁻¹
    let Q := 1+Y^2
    let dy := (-s*(2⁻¹*f)+c*(2⁻¹*f))*B⁻¹ + A*(-1*B^(-2:ℤ)*(-s*(2⁻¹*f) + -(c*(2⁻¹*f))))
    B ≠ 0 ∧ Q ≠ 0 ∧ (2*Y)*Q⁻¹ = c^2-s^2 ∧ (Y^2 + -1)*Q⁻¹ = 2*s*c ∧ dy = 2⁻¹*f*Q ∧ dy ≠ 0 := by
  intro A B Y Q dy
  have hAB : A*B = c^2-s^2 := by dsimp [A, B]; ring
  have hB : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ h)
  have hQ : Q = 2*(B^2)⁻¹ := by dsimp [Q, Y]; field_simp; dsimp [A, B]; linear_combination 2*hsc
  have hQ0 : Q ≠ 0 := by rw [hQ]; exact mul_ne_zero two_ne_zero (inv_ne_zero (pow_ne_zero 2 hB))
  have hy : dy = 2⁻¹*f*Q := by
    dsimp only [dy]
    rw [hQ]
    simp only [zpow_neg, zpow_ofNat]
    field_simp
    dsimp [A, B]
    linear_combination 2*hsc
  refine ⟨hB, hQ0, ?_, ?_, hy, by rw [hy]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero two_ne_zero) hf) hQ0⟩
  · rw [hQ]
    dsimp only [Y]
    field_simp
    exact hAB
  · rw [hQ]
    dsimp only [Y]
    field_simp
    dsimp [A, B]
    ring

/-- Substitute `y = sin(u/2) / cos(u/2)`, `u = e + f*x`, where `sin u ≠ 0`.
The residual receives the rational expression for sine. -/
def rationalSineHalfAngleRule (R : CalculusRule) (B : Expr → Expr) (phase : String := "e")
    (slope : String := "f") : CalculusRule :=
  let x := .var "x"
  let u := .app2 .mul (.pow (.int 2) (.int (-1))) (.app2 .add (.var phase) (.app2 .mul (.var slope) x))
  let y := .app2 .mul (.app1 .sin u) (.pow (.app1 .cos u) (.int (-1)))
  let invQ := .pow (.app2 .add (.int 1) (.pow x (.int 2))) (.int (-1))
  let sin := .app2 .mul (.app2 .mul (.int 2) x) invQ
  let k := .app2 .mul (.int 2) (.pow (.var slope) (.int (-1)))
  { R with
    id := R.id ++ "HalfAngleForm"
    shape := .antiderivSubst
    offCutComplex := []
    conditions := [.ne (.var slope) (.int 0)]
    result := .app2 .mul k (.var "I1")
    integrals := [("I1", .app2 .mul invQ (B sin))]
    substs := [("I1", y)]
    description := "Rational sine half-angle substitution preserving original power bases" }

/-- The rational sine value is nonzero and the chart has a nonzero Jacobian. -/
theorem rational_sine_half_angle_values {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (s c f : 𝕜) (hsc : s^2+c^2=1) (h : 2*s*c ≠ 0) (hf : f ≠ 0) :
    let Y := s*c⁻¹
    let Q := 1+Y^2
    let dy := c*(2⁻¹*f)*c⁻¹ + s*(-1*c^(-2:ℤ)*(-s*(2⁻¹*f)))
    c ≠ 0 ∧ Q ≠ 0 ∧ (2*Y)*Q⁻¹ = 2*s*c ∧ dy = 2⁻¹*f*Q ∧ dy ≠ 0 := by
  intro Y Q dy
  have hc : c ≠ 0 := right_ne_zero_of_mul h
  have hQ : Q = (c^2)⁻¹ := by dsimp [Q, Y]; field_simp; linear_combination hsc
  have hQ0 : Q ≠ 0 := by rw [hQ]; exact inv_ne_zero (pow_ne_zero 2 hc)
  have hy : dy = 2⁻¹*f*Q := by
    dsimp only [dy]
    rw [hQ]
    simp only [zpow_neg, zpow_ofNat]
    field_simp
    simpa [add_comm] using hsc
  refine ⟨hc, hQ0, ?_, hy, by rw [hy]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero two_ne_zero) hf) hQ0⟩
  rw [hQ]
  dsimp only [Y]
  field_simp

end OSR.Toolkit
