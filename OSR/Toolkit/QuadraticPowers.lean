module

public import OSR.FractionalPower.Toolkit
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

/-! # Powers of a quadratic trinomial, and a trinomial that is a square. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- For an integer `k`, `l m = n q` moves the factor `l^k m^k` over to `q`. -/
theorem pow_mul_pow_transfer_between_factors {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) {l m n q p : 𝕜}
    {k : ℤ} (h : l * m = n * q) (hl : P.powDefined l k) (hm : P.powDefined m k)
    (hq : P.powDefined q p) : P.powDefined n k ∧ P.powDefined q (k + p) ∧
      P.pow n k * P.pow q (k + p) = P.pow l k * P.pow m k * P.pow q p := by
  have hq0 := K.ne_zero _ _ hq
  have hn0 : n ≠ 0 := left_ne_zero_of_mul (h ▸ mul_ne_zero (K.ne_zero _ _ hl) (K.ne_zero _ _ hm))
  refine ⟨K.int_defined n k hn0, K.defined_of_eq_add_int k hq (add_comm _ _), ?_⟩
  rw [K.pow_eq_pow_mul_zpow k hq0 (add_comm _ _), K.pow_int, K.pow_int, K.pow_int, ← mul_zpow, h, mul_zpow]
  ring

theorem linear_mul_quadratic_eq_scaled_product {a b c d e f g h : 𝕜} (ha : a ≠ 0) (hc : c ≠ 0)
    (h1 : c * g ^ 2 + -(b * g * h) + a * h ^ 2 = 0)
    (h2 : c ^ 2 * d * g ^ 2 + -(a * c * e * g * h) + a ^ 2 * f * h ^ 2 = 0) {x : 𝕜}
    (h0 : g + h * x ≠ 0) : (g + h * x) * (d + e * x + f * x ^ 2) =
      (d * g * a⁻¹ + f * h * x * c⁻¹) * (a + b * x + c * x ^ 2) := by
  have hg : g ≠ 0 := by
    rintro rfl
    simp [ha] at h1
    simp [h1] at h0
  have hh : h ≠ 0 := by
    rintro rfl
    simp [hc] at h1
    exact hg h1
  have key : a * c * ((g + h * x) * (d + e * x + f * x ^ 2)) =
      (d * g * c + f * h * x * a) * (a + b * x + c * x ^ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero hg hh)
    linear_combination (x * d * c * g + x ^ 2 * a * f * h) * h1 - (x * g + x ^ 2 * h) * h2
  field_simp
  linear_combination key

theorem hasDerivAt_pow_quadratic {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {a b c t p : 𝕜} (h : P.powDefined (a + b * t + c * t ^ 2) p) :
    HasDerivAt (fun v => P.pow (a + b * v + c * v ^ 2) p)
      (p * P.pow (a + b * t + c * t ^ 2) p * (b + c * (2 * t)) / (a + b * t + c * t ^ 2)) t := by
  refine K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) h ?_
  exact ((((hasDerivAt_id' t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv (by simp)

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus
variable {K : Type*} [Field K]

/-- A zero discriminant is exactly the square-completion identity. The
subsequent change of exponent remains defined at a zero base. -/
theorem const_mul_quadratic_eq_sq_of_discriminant_zero [CharZero K] (a b c X : K) (rel : b^2 + -4*a*c=0) :
    c*(a+b*X+c*X^2) = (b*(2:K)⁻¹+c*X)^2 := by
  linear_combination (-1/4:K)*rel

theorem quadratic_zpow_eq_square_of_discriminant_zero [CharZero K] (a b c X : K) (j : ℤ) (rel : b^2+ -4*a*c=0)
    (guard : c≠0 ∨ j=0) (domain : j<0 → a+b*X+c*X^2≠0) :
    (j<0 → c≠0) ∧ c^j≠0 ∧ (2*j<0 → b*(2:K)⁻¹+c*X≠0) ∧
      (a+b*X+c*X^2)^j = (c^j)⁻¹ * (b*(2:K)⁻¹+c*X)^(2*j) := by
  rcases guard with hc|rfl
  · have hs := const_mul_quadratic_eq_sq_of_discriminant_zero a b c X rel
    have hcj := zpow_ne_zero j hc
    refine ⟨fun _ => hc, hcj, ?_, ?_⟩
    · intro neg zero
      have hh := mul_ne_zero hc (domain (by omega))
      rw [hs,zero] at hh
      norm_num at hh
    · have h := congrArg (fun y : K => y^j) hs
      simp only [mul_zpow] at h
      rw [show (b*2⁻¹+c*X)^(2*j)=((b*2⁻¹+c*X)^2)^j by rw [←zpow_natCast,←zpow_mul]; norm_num]
      rw [←h]
      field_simp [hcj]
  · simp

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_sq (t : 𝕜) : HasDerivAt (fun v => v ^ 2) (2 * t) t := by
  simpa using hasDerivAt_pow 2 t

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A local minimum with value `0` has derivative `0`. -/
theorem derivative_eq_zero_of_eventually_nonneg {q : ℝ → ℝ} {q' t : ℝ} (h : ∀ᶠ x in 𝓝 t, 0 ≤ q x)
    (h0 : q t = 0) (hq : HasDerivAt q q' t) : q' = 0 :=
  IsLocalMin.hasDerivAt_eq_zero (h.mono fun x hx => by rw [h0]; exact hx) hq

theorem quadratic_deriv (a b c t : ℝ) :
    HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
  refine ((((hasDerivAt_id t).const_mul b).const_add a).fun_add
    ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
  norm_num
  ring

end

end OSR.Toolkit
