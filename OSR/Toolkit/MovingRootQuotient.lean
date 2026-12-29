module

public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RootQuotient

@[expose] public section

/-! A moving ratio of two square roots of affine functions has a rational inverse in the square
of its value. Its Jacobian does not divide by either slope, so the substitution also works when
one affine function is constant. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

def quotientInverseDenominator : Expr :=
  .app2 .add (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))) (.app1 .neg (.var "e"))

def quotientInverse : Expr :=
  .app2 .div (.app2 .add (.var "d") (.app1 .neg (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))))
    quotientInverseDenominator

def quotientDeterminant : Expr :=
  .app2 .add (.app2 .mul (.var "e") (.var "f")) (.app1 .neg (.app2 .mul (.var "d") (.var "g")))

def quotientJacobian : Expr :=
  .app2 .div (.app2 .mul (.app2 .mul (.int 2) quotientDeterminant) (.var "x"))
    (.pow quotientInverseDenominator (.int 2))

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The inverse relation and the derivative after pulling the rational Jacobian back to `x`. -/
theorem InterpretationLaws.moving_root_quotient_at (L : InterpretationLaws I P)
    {d e f g t : 𝕜} (hΔ : e * f + -(d * g) ≠ 0)
    (hd : I.rootDefined (d + e * t) 2) (hf : I.rootDefined (f + g * t) 2)
    (du : d + e * t ≠ 0) (fv : f + g * t ≠ 0)
    (hder₁ : HasStrictDerivAt (fun v => I.root (d + e * v) 2)
      (e * (2 * I.root (d + e * t) 2)⁻¹) t)
    (hder₂ : HasStrictDerivAt (fun v => I.root (f + g * v) 2)
      (g * (2 * I.root (f + g * t) 2)⁻¹) t) :
    let Y v := I.root (d + e * v) 2 * (I.root (f + g * v) 2)⁻¹
    let S := g * (Y t) ^ 2 + -e
    let N := d + -(f * (Y t) ^ 2)
    S ≠ 0 ∧ N * S⁻¹ = t ∧
      ∃ D, HasStrictDerivAt Y D t ∧ D ≠ 0 ∧
        (2 * (e * f + -(d * g)) * Y t) * (S ^ 2)⁻¹ * D = 1 := by
  dsimp only
  let u := d + e * t
  let w := f + g * t
  let r := I.root u 2
  let s := I.root w 2
  let y := r * s⁻¹
  let Δ := e * f + -(d * g)
  have hr := L.root_sq_eq_and_root_ne_zero ⟨hd, du⟩
  have hs := L.root_sq_eq_and_root_ne_zero ⟨hf, fv⟩
  have hy : y ^ 2 = u * w⁻¹ := by
    dsimp [y, r, s, u, w]
    rw [mul_pow, inv_pow, hr.2.2.1, hs.2.2.1]
  have heq : g * y ^ 2 + -e = -Δ * w⁻¹ := by
    rw [hy]
    dsimp [u, w, Δ]
    field_simp [fv, add_comm, mul_comm]
    ring
  have hn : d + -(f * y ^ 2) = t * (-Δ * w⁻¹) := by
    rw [hy]
    dsimp [u, w, Δ]
    field_simp [fv, add_comm, mul_comm]
    ring
  have hNZ : -Δ * w⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hΔ) (inv_ne_zero fv)
  change g * y ^ 2 + -e ≠ 0 ∧ (d + -(f * y ^ 2)) * (g * y ^ 2 + -e)⁻¹ = t ∧ _
  rw [heq, hn]
  refine ⟨hNZ, by rw [mul_assoc, mul_inv_cancel₀ hNZ, mul_one], ?_⟩
  have hD := hasStrictDerivAt_root_div_root (rN := fun v => I.root (d + e * v) 2)
    (rD := fun v => I.root (f + g * v) 2) (v := t)
    ⟨hr.2.2.2, hr.2.2.1, hder₁⟩ ⟨hs.2.2.2, hs.2.2.1, hder₂⟩
  have hΔ' : e * w - u * g = Δ := by dsimp [w, u, Δ]; ring
  rw [hΔ'] at hD
  let D := Δ * (2 * w * s * r)⁻¹
  have hD0 : D ≠ 0 := mul_ne_zero hΔ (inv_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero two_ne_zero fv) hs.2.2.2) hr.2.2.2))
  refine ⟨D, hD, hD0, ?_⟩
  change 2 * Δ * y * ((-Δ * w⁻¹) ^ 2)⁻¹ * D = 1
  dsimp only [y, D]
  have hs' : s ^ 2 = w := hs.2.2.1
  have hs₀ : s ≠ 0 := hs.2.2.2
  have hr₀ : r ≠ 0 := hr.2.2.2
  change Δ ≠ 0 at hΔ
  change w ≠ 0 at fv
  field_simp
  rw [← hs']

end OSR.Toolkit
