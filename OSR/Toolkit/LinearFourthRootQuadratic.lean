module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Module.ModuleTopology
import OSR.Toolkit.CubicBinomialSquareRoot

/-!
# The slopes in the antiderivatives of `(a + b x²)^(-1/4)/(c + d x)` and `x (a + b x²)^(-3/4)/(c + d x)`

For `b c² + 2 a d² = 0`, over any field with derivatives. Here `w` is the fourth root of `a + b x²` and `q` that of `-a`.
-/

@[expose] public section

namespace OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The squares under the two inverse tangents multiply to a fourth power. -/
theorem linear_fourth_root_squares {K : Type} [Field K] {a b c d q w t : K} (hq : q ^ 4 = -a) (h : b * c ^ 2 + 2 * a * d ^ 2 = 0) (c0 : c ≠ 0) (hw : w ^ 4 = a + b * t ^ 2) :
    ((q ^ 2 * (c + d * t) - c * w ^ 2) ^ 2 + (c * q * w) ^ 2) * ((q ^ 2 * (c + d * t) + c * w ^ 2) ^ 2 - (c * q * w) ^ 2) = q ^ 8 * (c + d * t) ^ 4 := by
  obtain ⟨y, hy⟩ : ∃ y, y = d * t * c⁻¹ := ⟨_, rfl⟩
  have hy' : d * t = c * y := by rw [hy]; field_simp
  have hw' : w ^ 4 = q ^ 4 * (2 * y ^ 2 - 1) := by
    rw [hw, hq, hy]; field_simp; linear_combination t ^ 2 * h
  rw [hy']
  linear_combination c ^ 4 * w ^ 4 * hw'

/-- The slopes of the two arguments over the squares, for `w = (a + b x²)^(1/4)`. -/
theorem linear_fourth_root_slopes {a b c d q w w' t : 𝕜} (hq : q ^ 4 = -a) (h : b * c ^ 2 + 2 * a * d ^ 2 = 0) (c0 : c ≠ 0) (q0 : q ≠ 0) (w0 : w ≠ 0)
    (L0 : c + d * t ≠ 0) (hw : w ^ 4 = a + b * t ^ 2) (hw' : 2 * w ^ 3 * w' = b * t) :
    (q ^ 2 * (c + d * t) - c * w ^ 2) ^ 2 + (c * q * w) ^ 2 ≠ 0 ∧ (q ^ 2 * (c + d * t) + c * w ^ 2) ^ 2 - (c * q * w) ^ 2 ≠ 0 ∧
    (c * q * w' * (q ^ 2 * (c + d * t) - c * w ^ 2) - c * q * w * (q ^ 2 * d - c * (2 * w * w'))) * ((q ^ 2 * (c + d * t) - c * w ^ 2) ^ 2 + (c * q * w) ^ 2)⁻¹ =
      d * q * (c * w ^ 2 + q ^ 2 * d * t) * (c * (c + d * t) * w ^ 3)⁻¹ ∧
    (c * q * w' * (q ^ 2 * (c + d * t) + c * w ^ 2) - c * q * w * (q ^ 2 * d + c * (2 * w * w'))) * ((q ^ 2 * (c + d * t) + c * w ^ 2) ^ 2 - (c * q * w) ^ 2)⁻¹ =
      d * q * (q ^ 2 * d * t - c * w ^ 2) * (c * (c + d * t) * w ^ 3)⁻¹ := by
  have P := linear_fourth_root_squares hq h c0 hw
  have P0 : q ^ 8 * (c + d * t) ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero 8 q0) (pow_ne_zero 4 L0)
  rw [← P] at P0
  have E1 := left_ne_zero_of_mul P0
  have E2 := right_ne_zero_of_mul P0
  refine ⟨E1, E2, ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = d * t * c⁻¹ := ⟨_, rfl⟩
  have hy' : d * t = c * y := by rw [hy]; field_simp
  have hw4 : w ^ 4 = q ^ 4 * (2 * y ^ 2 - 1) := by rw [hw, hq, hy]; field_simp; linear_combination t ^ 2 * h
  have hw1 : w' = q ^ 4 * d * y * (c * w ^ 3)⁻¹ := by
    rw [hy, hq]; field_simp; linear_combination c ^ 2 * 2⁻¹ * hw' + t * 2⁻¹ * h
  have e : c + d * t = c * (1 + y) := by rw [hy']; ring
  rw [e] at E1 E2 L0 ⊢
  have y1 := right_ne_zero_of_mul L0
  rw [mul_assoc (q ^ 2) d t, hy', hw1]
  constructor
  · rw [← div_eq_mul_inv, div_eq_iff E1]
    field_simp
    linear_combination -d * w ^ 2 * hw4
  · rw [← div_eq_mul_inv, div_eq_iff E2]
    field_simp
    linear_combination d * w ^ 2 * hw4

/-- **The antiderivative of `(a + b x²)^(-1/4)/(c + d x)`**, for functions `F` and `G` with the slopes `(1 + u²)⁻¹` and `(1 - u²)⁻¹`. -/
theorem hasDerivAt_linear_fourth_root {F G W : 𝕜 → 𝕜} {a b c d q w' t : 𝕜} {U : Set 𝕜} (hU : (0 : 𝕜) ∉ U)
    (hF : ∀ u, 1 + 1 * u ^ 2 ∈ U → HasDerivAt F (1 + 1 * u ^ 2)⁻¹ u) (hG : ∀ u, 1 + -1 * u ^ 2 ∈ U → HasDerivAt G (1 + -1 * u ^ 2)⁻¹ u)
    (hq : q ^ 4 = -a) (h : b * c ^ 2 + 2 * a * d ^ 2 = 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (q0 : q ≠ 0) (hW : HasDerivAt W w' t) (w0 : W t ≠ 0)
    (L0 : c + d * t ≠ 0) (hw : W t ^ 4 = a + b * t ^ 2) (hw' : 2 * W t ^ 3 * w' = b * t)
    (n1 : q ^ 2 * (c + d * t) - c * W t ^ 2 ≠ 0) (n2 : q ^ 2 * (c + d * t) + c * W t ^ 2 ≠ 0)
    (h1 : 1 + 1 * (c * q * W t * (q ^ 2 * (c + d * t) - c * W t ^ 2)⁻¹) ^ 2 ∈ U) (h2 : 1 + -1 * (c * q * W t * (q ^ 2 * (c + d * t) + c * W t ^ 2)⁻¹) ^ 2 ∈ U) :
    HasDerivAt (fun v => (2 * d * q)⁻¹ * F (c * q * W v * (q ^ 2 * (c + d * v) - c * W v ^ 2)⁻¹) + -(2 * d * q)⁻¹ * G (c * q * W v * (q ^ 2 * (c + d * v) + c * W v ^ 2)⁻¹))
      ((c + d * t) * W t)⁻¹ t ∧
    HasDerivAt (fun v => c * (2 * d ^ 2 * q ^ 3)⁻¹ * F (c * q * W v * (q ^ 2 * (c + d * v) - c * W v ^ 2)⁻¹) + c * (2 * d ^ 2 * q ^ 3)⁻¹ * G (c * q * W v * (q ^ 2 * (c + d * v) + c * W v ^ 2)⁻¹))
      (t * ((c + d * t) * W t ^ 3)⁻¹) t := by
  obtain ⟨-, -, s1, s2⟩ := linear_fourth_root_slopes hq h c0 q0 w0 L0 hw hw'
  have dL : HasDerivAt (fun v => q ^ 2 * (c + d * v)) (q ^ 2 * d) t := by simpa using (((hasDerivAt_id' t).const_mul d).const_add c).const_mul (q ^ 2)
  have dW : HasDerivAt (fun v => c * W v ^ 2) (c * (2 * W t * w')) t := by simpa using (hW.fun_pow 2).const_mul c
  have d1 := hasDerivAt_quotient_of_mem hU hF (hW.const_mul (c * q)) (dL.fun_sub dW) n1 h1
  have d2 := hasDerivAt_quotient_of_mem hU hG (hW.const_mul (c * q)) (dL.fun_add dW) n2 h2
  rw [one_mul, s1] at d1
  rw [neg_one_mul, ← sub_eq_add_neg, s2] at d2
  clear s1 s2 n1 n2 h1 h2 hw hw' dL dW hF hG hW hq h
  constructor
  · refine ((d1.const_mul _).fun_add (d2.const_mul _)).congr_deriv ?_
    field_simp
    ring
  · refine ((d1.const_mul _).fun_add (d2.const_mul _)).congr_deriv ?_
    field_simp
    ring

/-- The same antiderivatives with the reciprocal argument under the inverse tangent, which has no poles: `n1` is not needed. -/
theorem hasDerivAt_linear_fourth_root_reciprocal {F G W : 𝕜 → 𝕜} {a b c d q w' t : 𝕜} {U : Set 𝕜} (hU : (0 : 𝕜) ∉ U)
    (hF : ∀ u, 1 + 1 * u ^ 2 ∈ U → HasDerivAt F (1 + 1 * u ^ 2)⁻¹ u) (hG : ∀ u, 1 + -1 * u ^ 2 ∈ U → HasDerivAt G (1 + -1 * u ^ 2)⁻¹ u)
    (hq : q ^ 4 = -a) (h : b * c ^ 2 + 2 * a * d ^ 2 = 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (q0 : q ≠ 0) (hW : HasDerivAt W w' t) (w0 : W t ≠ 0)
    (L0 : c + d * t ≠ 0) (hw : W t ^ 4 = a + b * t ^ 2) (hw' : 2 * W t ^ 3 * w' = b * t)
    (n2 : q ^ 2 * (c + d * t) + c * W t ^ 2 ≠ 0)
    (h1 : 1 + 1 * ((q ^ 2 * (c + d * t) - c * W t ^ 2) * (c * q * W t)⁻¹) ^ 2 ∈ U) (h2 : 1 + -1 * (c * q * W t * (q ^ 2 * (c + d * t) + c * W t ^ 2)⁻¹) ^ 2 ∈ U) :
    HasDerivAt (fun v => -(2 * d * q)⁻¹ * F ((q ^ 2 * (c + d * v) - c * W v ^ 2) * (c * q * W v)⁻¹) + -(2 * d * q)⁻¹ * G (c * q * W v * (q ^ 2 * (c + d * v) + c * W v ^ 2)⁻¹))
      ((c + d * t) * W t)⁻¹ t ∧
    HasDerivAt (fun v => -(c * (2 * d ^ 2 * q ^ 3)⁻¹) * F ((q ^ 2 * (c + d * v) - c * W v ^ 2) * (c * q * W v)⁻¹) + c * (2 * d ^ 2 * q ^ 3)⁻¹ * G (c * q * W v * (q ^ 2 * (c + d * v) + c * W v ^ 2)⁻¹))
      (t * ((c + d * t) * W t ^ 3)⁻¹) t := by
  obtain ⟨-, -, s1, s2⟩ := linear_fourth_root_slopes hq h c0 q0 w0 L0 hw hw'
  have dL : HasDerivAt (fun v => q ^ 2 * (c + d * v)) (q ^ 2 * d) t := by simpa using (((hasDerivAt_id' t).const_mul d).const_add c).const_mul (q ^ 2)
  have dW : HasDerivAt (fun v => c * W v ^ 2) (c * (2 * W t * w')) t := by simpa using (hW.fun_pow 2).const_mul c
  have d1 := hasDerivAt_quotient_of_mem hU hF (dL.fun_sub dW) (hW.const_mul (c * q)) (mul_ne_zero (mul_ne_zero c0 q0) w0) h1
  have d2 := hasDerivAt_quotient_of_mem hU hG (hW.const_mul (c * q)) (dL.fun_add dW) n2 h2
  have s1' : ((q ^ 2 * d - c * (2 * W t * w')) * (c * q * W t) - (q ^ 2 * (c + d * t) - c * W t ^ 2) * (c * q * w')) * ((c * q * W t) ^ 2 + 1 * (q ^ 2 * (c + d * t) - c * W t ^ 2) ^ 2)⁻¹ =
      -(d * q * (c * W t ^ 2 + q ^ 2 * d * t) * (c * (c + d * t) * W t ^ 3)⁻¹) := by
    rw [← s1, one_mul, add_comm ((c * q * W t) ^ 2)]; ring
  rw [s1'] at d1
  rw [neg_one_mul, ← sub_eq_add_neg, s2] at d2
  clear s1 s2 s1' n2 h1 h2 hw hw' dL dW hF hG hW hq h
  constructor
  · refine ((d1.const_mul _).fun_add (d2.const_mul _)).congr_deriv ?_
    field_simp
    ring
  · refine ((d1.const_mul _).fun_add (d2.const_mul _)).congr_deriv ?_
    field_simp
    ring

end OSR.Toolkit
