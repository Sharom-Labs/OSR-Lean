module

public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.FactorSlope
import OSR.Toolkit.ReciprocalQuadratic

@[expose] public section

/-! # `1/(ψ (a + b W))` for `W' = w/φ`, where `φ/ψ` is locally constant -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `ln(a + b W) φ/(b w ψ)` has the derivative `1/(ψ (a + b W))`, for `W' = w/φ`. `φ` and `ψ` have the same slope. -/
theorem IsLogarithmOn.over_root {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : IsLogarithmOn g S) {φ ψ W : 𝕜 → 𝕜} {r a b w t : 𝕜}
    (hφ : HasLogarithmicDerivativeAt φ r t) (hψ : HasLogarithmicDerivativeAt ψ r t) (hW : HasDerivAt W (w * (φ t)⁻¹) t) (b0 : b ≠ 0) (w0 : w ≠ 0)
    (hS : S (a + b * W t)) :
    HasDerivAt (fun v => (b * w)⁻¹ * (φ v * (ψ v)⁻¹) * g (a + b * W v)) (ψ t * (a + b * W t))⁻¹ t := by
  have f0 := hφ.1
  have p0 := hψ.1
  have y0 := G.ne _ hS
  have hq := (hφ.mul hψ.inv).hasDerivAt_zero (by ring)
  refine ((hq.const_mul (b * w)⁻¹).fun_mul (G.comp ((hW.const_mul b).const_add a) hS)).congr_deriv ?_
  generalize φ t = f at *
  generalize ψ t = p at *
  generalize a + b * W t = y at *
  field_simp
  ring

/-- `√(1 + c² x²)` and `√(d + e x²)` have the same slope for `e = c² d`. -/
theorem proportional_radicand_roots_same_logarithmic_derivative [CharZero 𝕜] (L : InterpretationLaws I P) {c d e t : 𝕜} (he : e = c ^ 2 * d)
    (h1 : I.rootDefined (1 + c ^ 2 * t ^ 2) 2) (z0 : 1 + c ^ 2 * t ^ 2 ≠ 0)
    (hr : I.rootDefined (d + e * t ^ 2) 2) (u0 : d + e * t ^ 2 ≠ 0) :
    ∃ r, HasLogarithmicDerivativeAt (fun v => I.root (1 + c ^ 2 * v ^ 2) 2) r t ∧ HasLogarithmicDerivativeAt (fun v => I.root (d + e * v ^ 2) 2) r t := by
  have sZ : HasLogarithmicDerivativeAt (fun v => 1 + c ^ 2 * v ^ 2) (2 * c ^ 2 * t * (1 + c ^ 2 * t ^ 2)⁻¹) t :=
    ⟨z0, (((hasDerivAt_pow 2 t).const_mul (c ^ 2)).const_add 1).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      generalize 1 + c ^ 2 * t ^ 2 = z at z0 ⊢
      field_simp)⟩
  have sU : HasLogarithmicDerivativeAt (fun v => d + e * v ^ 2) (2 * c ^ 2 * t * (1 + c ^ 2 * t ^ 2)⁻¹) t :=
    ⟨u0, (((hasDerivAt_pow 2 t).const_mul e).const_add d).congr_deriv (by
      beta_reduce
      rw [show d + e * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) by rw [he]; ring, he]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      generalize 1 + c ^ 2 * t ^ 2 = z at z0 ⊢
      field_simp)⟩
  exact ⟨_, sZ.root L h1, sU.root L hr⟩

theorem radicand_ne_zero_of_root_ne_zero (L : InterpretationLaws I P) {u : 𝕜} (h : I.rootDefined u 2) (h0 : I.root u 2 ≠ 0) : u ≠ 0 := fun h2 =>
  h0 (pow_eq_zero_iff two_ne_zero |>.1 ((L.root_sq _ h).trans h2))

/-- `arcsinh(c x)' = c/√(1 + c² x²)`. -/
theorem hasDerivAt_arcsinh_mul (ic : InverseFunctionDerivativeLaws I) {c t : 𝕜} (h : I.fnDefined .arcsinh (c * t)) :
    I.rootDefined (1 + c ^ 2 * t ^ 2) 2 ∧ 1 + c ^ 2 * t ^ 2 ≠ 0 ∧
      HasDerivAt (fun v => I.fn .arcsinh (c * v)) (c * (I.root (1 + c ^ 2 * t ^ 2) 2)⁻¹) t := by
  have h1 := ic.arcsinh_root _ h
  have hd := ic.arcsinh _ h
  rw [mul_pow] at h1 hd
  exact ⟨h1.1, h1.2, (hd.comp t (by simpa using (hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)⟩

end OSR.Toolkit
