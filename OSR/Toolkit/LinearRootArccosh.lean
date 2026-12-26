module

public import OSR.Interp
import OSR.FractionalPower.ComplexArccosh
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticPiComplex

@[expose] public section

namespace OSR.Toolkit

open OSR.FractionalPower

/-- Differentiate arccosh after scaling the two linear radicals by positive real constants. -/
theorem linear_root_arccosh_slopes {a q : ℝ} {b t : ℂ} (ha : 0 < a) (hq : 0 < q) (b0 : b ≠ 0)
    (hU : (a : ℂ) + b * t ∈ Complex.slitPlane) (hV : (q : ℂ) * (b * t - a) ∈ Complex.slitPlane) :
    let U (v : ℂ) := (a : ℂ) + b * v
    let V (v : ℂ) := (q : ℂ) * (b * v - a)
    let z (v : ℂ) := b * v * (a : ℂ)⁻¹
    z t - 1 ∈ Complex.slitPlane ∧
      HasDerivAt (fun v => ComplexFunctions.arccosh (z v) * (b * ComplexFunctions.sqrt q)⁻¹)
        (ComplexFunctions.sqrt (U t) * ComplexFunctions.sqrt (V t))⁻¹ t := by
  let z (v : ℂ) := b * v * (a : ℂ)⁻¹
  have a0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e₁ : (a : ℂ) + b * t = a * (z t + 1) := by dsimp only [z]; field_simp [a0]; ring
  have e₂ : (q : ℂ) * (b * t - a) = (a * q : ℝ) * (z t - 1) := by
    push_cast; dsimp only [z]; field_simp [a0]
  obtain ⟨_, eU⟩ := mem_slitPlane_and_sqrt_of_pos_mul ha e₁ hU
  obtain ⟨hZ, eV⟩ := mem_slitPlane_and_sqrt_of_pos_mul (mul_pos ha hq) e₂ hV
  have dZ : HasDerivAt z (b * (a : ℂ)⁻¹) t := by simpa using ((hasDerivAt_id' t).const_mul b).mul_const (a : ℂ)⁻¹
  have sq : ComplexFunctions.sqrt (a * q : ℝ) = ComplexFunctions.sqrt a * ComplexFunctions.sqrt q := by
    rw [complex_sqrt_ofReal (mul_pos ha hq).le, complex_sqrt_ofReal ha.le, complex_sqrt_ofReal hq.le, Real.sqrt_mul ha.le, Complex.ofReal_mul]
  have sq2 : ComplexFunctions.sqrt a * ComplexFunctions.sqrt a = (a : ℂ) := by
    rw [complex_sqrt_ofReal ha.le, ← Complex.ofReal_mul, Real.mul_self_sqrt ha.le]
  have q0 : ComplexFunctions.sqrt q ≠ 0 := by simp only [ne_eq, complex_sqrt_eq_zero]; exact_mod_cast hq.ne'
  refine ⟨hZ, (((ComplexArccosh.hasStrictDerivAt_arccosh hZ).hasDerivAt.comp t dZ).mul_const
    (b * ComplexFunctions.sqrt q)⁻¹).congr_deriv ?_⟩
  rw [eU, eV, sq, show (ComplexFunctions.sqrt a * ComplexFunctions.sqrt (z t + 1)) *
    ((ComplexFunctions.sqrt a * ComplexFunctions.sqrt q) * ComplexFunctions.sqrt (z t - 1)) =
    (ComplexFunctions.sqrt a * ComplexFunctions.sqrt a) * ComplexFunctions.sqrt q *
      (ComplexFunctions.sqrt (z t - 1) * ComplexFunctions.sqrt (z t + 1)) by ring, sq2]
  field_simp [a0, b0, q0]

end OSR.Toolkit
