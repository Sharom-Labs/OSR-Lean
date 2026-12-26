module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Module.ModuleTopology
import OSR.Toolkit.CubicBinomialSquareRoot

/-!
# The antiderivative of `√(a + b x⁴)/(c + d x⁴)` for `b c + a d = 0`

Over any field with derivatives, for functions with the slopes `(1 + u²)⁻¹` and `(1 - u²)⁻¹`. Here `q` is a fourth root of `-a b`.
-/

@[expose] public section

namespace OSR.Toolkit

/-- One plus or minus the square of the argument of an inverse function, times a denominator. -/
theorem quartic_square_root_square {K : Type} [Field K] {ε a b q r t : K} (hε : ε ^ 2 = 1) (hq : q ^ 4 = -(a * b)) (hr : r ^ 2 = a + b * t ^ 4) :
    (a * r) ^ 2 + ε * (q * t * (a + ε * (q ^ 2 * t ^ 2))) ^ 2 = a * (a - b * t ^ 4) * (a + ε * (q ^ 2 * t ^ 2)) := by
  linear_combination a ^ 2 * hr + (2 * a * t ^ 4 + ε * q ^ 2 * t ^ 6) * hq + (2 * a * q ^ 4 * t ^ 4 + ε * q ^ 6 * t ^ 6) * hε

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The slope of the argument over that square. -/
theorem quartic_square_root_slope {ε a b q r r' t : 𝕜} (hε : ε ^ 2 = 1) (hq : q ^ 4 = -(a * b)) (hr : r ^ 2 = a + b * t ^ 4) (hr' : 2 * r * r' = 4 * b * t ^ 3)
    (a0 : a ≠ 0) (r0 : r ≠ 0) (m0 : a - b * t ^ 4 ≠ 0) :
    a + ε * (q ^ 2 * t ^ 2) ≠ 0 ∧ (a * r) ^ 2 + ε * (q * t * (a + ε * (q ^ 2 * t ^ 2))) ^ 2 ≠ 0 ∧
    (q * (a + ε * (3 * q ^ 2 * t ^ 2)) * (a * r) - q * t * (a + ε * (q ^ 2 * t ^ 2)) * (a * r')) * ((a * r) ^ 2 + ε * (q * t * (a + ε * (q ^ 2 * t ^ 2))) ^ 2)⁻¹ =
      q * (a ^ 2 + 2 * ε * a * (q ^ 2 * t ^ 2) - q ^ 4 * t ^ 4) * (a * r * (a - b * t ^ 4))⁻¹ := by
  have z0 : a + ε * (q ^ 2 * t ^ 2) ≠ 0 := fun h => mul_ne_zero a0 (pow_ne_zero 2 r0) (by
    linear_combination (a - ε * (q ^ 2 * t ^ 2)) * h + a * hr + t ^ 4 * hq + q ^ 4 * t ^ 4 * hε)
  have e := quartic_square_root_square hε hq hr
  have e0 : a * (a - b * t ^ 4) * (a + ε * (q ^ 2 * t ^ 2)) ≠ 0 := mul_ne_zero (mul_ne_zero a0 m0) z0
  refine ⟨z0, by rwa [e], ?_⟩
  have h1 : r' = 2 * b * t ^ 3 * r⁻¹ := by field_simp; linear_combination 2⁻¹ * hr'
  have h2 : q * a * ((a + 3 * ε * q ^ 2 * t ^ 2) * r ^ 2 - 2 * b * t ^ 4 * (a + ε * q ^ 2 * t ^ 2)) =
      q * (a ^ 2 + 2 * ε * a * q ^ 2 * t ^ 2 - q ^ 4 * t ^ 4) * (a + ε * q ^ 2 * t ^ 2) := by
    linear_combination (3 * a * ε * q ^ 3 * t ^ 2 + a ^ 2 * q) * hr + (-2 * a * q ^ 5 * t ^ 4) * hε + (ε * q ^ 3 * t ^ 6 - a * q * t ^ 4) * hq
  rw [e, h1, ← div_eq_mul_inv, div_eq_iff e0]
  clear e e0 h1 hr hr' hq
  generalize a - b * t ^ 4 = M at *
  field_simp
  linear_combination h2

/-- **The antiderivative of `√(a + b x⁴)/(c + d x⁴)`** for `b c + a d = 0`, for functions `F` and `G` with the slopes `(1 + u²)⁻¹` and `(1 - u²)⁻¹`. -/
theorem hasDerivAt_quartic_square_root {F G S : 𝕜 → 𝕜} {a b c d q r' t : 𝕜} {U V : Set 𝕜} (hU : (0 : 𝕜) ∉ U) (hV : (0 : 𝕜) ∉ V)
    (hF : ∀ u, 1 + 1 * u ^ 2 ∈ U → HasDerivAt F (1 + 1 * u ^ 2)⁻¹ u) (hG : ∀ u, 1 + -1 * u ^ 2 ∈ V → HasDerivAt G (1 + -1 * u ^ 2)⁻¹ u)
    (hq : q ^ 4 = -(a * b)) (h : b * c + a * d = 0) (a0 : a ≠ 0) (c0 : c ≠ 0) (q0 : q ≠ 0) (hS : HasDerivAt S r' t) (r0 : S t ≠ 0) (hr : S t ^ 2 = a + b * t ^ 4)
    (hr' : 2 * S t * r' = 4 * b * t ^ 3) (J0 : c + d * t ^ 4 ≠ 0)
    (h1 : 1 + 1 * (q * t * (a + 1 * (q ^ 2 * t ^ 2)) * (a * S t)⁻¹) ^ 2 ∈ U) (h2 : 1 + -1 * (q * t * (a + -1 * (q ^ 2 * t ^ 2)) * (a * S t)⁻¹) ^ 2 ∈ V) :
    HasDerivAt (fun v => a * (2 * c * q)⁻¹ * F (q * v * (a + 1 * (q ^ 2 * v ^ 2)) * (a * S v)⁻¹) + a * (2 * c * q)⁻¹ * G (q * v * (a + -1 * (q ^ 2 * v ^ 2)) * (a * S v)⁻¹))
      (S t * (c + d * t ^ 4)⁻¹) t := by
  have J : c + d * t ^ 4 = c * a⁻¹ * (a - b * t ^ 4) := by field_simp; linear_combination t ^ 4 * h
  have m0 : a - b * t ^ 4 ≠ 0 := fun h => J0 (by rw [J, h, mul_zero])
  have dN (ε : 𝕜) : HasDerivAt (fun v => q * v * (a + ε * (q ^ 2 * v ^ 2))) (q * (a + ε * (3 * q ^ 2 * t ^ 2))) t := by
    refine (((hasDerivAt_id' t).const_mul q).fun_mul (((((hasDerivAt_id' t).fun_pow 2).const_mul (q ^ 2)).const_mul ε).const_add a)).congr_deriv ?_
    push_cast; ring
  have D0 : a * S t ≠ 0 := mul_ne_zero a0 r0
  have d1 := hasDerivAt_quotient_of_mem hU hF (dN 1) (hS.const_mul a) D0 h1
  have d2 := hasDerivAt_quotient_of_mem hV hG (dN (-1)) (hS.const_mul a) D0 h2
  rw [(quartic_square_root_slope (ε := 1) (by norm_num) hq hr hr' a0 r0 m0).2.2] at d1
  rw [(quartic_square_root_slope (ε := -1) (by norm_num) hq hr hr' a0 r0 m0).2.2] at d2
  refine ((d1.const_mul _).fun_add (d2.const_mul _)).congr_deriv ?_
  rw [J]
  clear d1 d2 h1 h2 dN hF hG hS J J0 hr' D0
  have key : 2 * (a ^ 2 - q ^ 4 * t ^ 4) = 2 * a * S t ^ 2 := by linear_combination -2 * t ^ 4 * hq - 2 * a * hr
  generalize S t = r at *
  generalize a - b * t ^ 4 = M at *
  field_simp
  linear_combination key

end OSR.Toolkit
