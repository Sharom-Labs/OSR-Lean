module

public import OSR.RubiExtension.Toolkit.RationalTerminal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Rationalizing a single even quadratic radical

The power of the original binomial can be shifted by an integer to the
reciprocal radical before using this substitution. On a chart with
positive intercept the denominator is nonzero even at the origin; the
formula does not use a secant with a removable `0/0` there.
-/
namespace OSR.RubiExtension.Toolkit

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- Parametrize `Y² = α² + bx²` using `u = x/(Y+α)`. -/
theorem even_conic_chart {Y : K → K} {a b x : K} (ha : a ≠ 0)
    (hY : Y x ≠ 0) (hplus : Y x+a ≠ 0) (hsq : Y x^2 = a^2+b*x^2)
    (hY' : HasDerivAt Y (b*x/Y x) x) :
    let u (v : K) := v/(Y v+a)
    let v := u x
    let d := 1-b*v^2
    d ≠ 0 ∧ x = 2*a*v/d ∧ Y x = a*(1+b*v^2)/d ∧
      HasDerivAt u (d/(2*Y x)) x := by
  dsimp only
  set v := x/(Y x+a) with hv
  have hd : 1-b*v^2 = 2*a/(Y x+a) := by
    rw [hv]
    field_simp [hplus]
    linear_combination hsq
  have hd₀ : 1-b*v^2 ≠ 0 := hd ▸ div_ne_zero (mul_ne_zero two_ne_zero ha) hplus
  refine ⟨hd₀, ?_, ?_, ?_⟩
  · rw [hd, hv]; field_simp [hplus, ha]
  · rw [hd, hv]; field_simp [hplus, ha]
    linear_combination hsq
  · refine (((hasDerivAt_id x).fun_div (hY'.add_const a) hplus)).congr_deriv ?_
    rw [hd]
    simp only [id_eq, one_mul]
    field_simp [hplus, hY]
    linear_combination hsq

/-- Compose an existing rational primitive in the slope variable. The
original factor `R` becomes rational after using the first two inverse
formulas; the change in the differential is just `2 / (1-b*u²)`. -/
theorem even_conic_rational_terminal {F Y : K → K} {a b x R : K} (ha : a ≠ 0)
    (hY : Y x ≠ 0) (hplus : Y x+a ≠ 0) (hsq : Y x^2 = a^2+b*x^2)
    (hY' : HasDerivAt Y (b*x/Y x) x)
    (hF : HasDerivAt F (2*R/(1-b*(x/(Y x+a))^2)) (x/(Y x+a))) :
    HasDerivAt (fun t => F (t/(Y t+a))) (R/Y x) x := by
  obtain ⟨hd, -, -, hu⟩ := even_conic_chart ha hY hplus hsq hY'
  refine (hF.comp x hu).congr_deriv ?_
  dsimp only at hd ⊢
  generalize (1-b*(x/(Y x+a))^2) = e at hd ⊢
  field_simp [hd, hY]

/-- The slope-based Euler coordinate, using `β² = b`. It has no division
by the intercept radical and therefore also works for negative intercept
when the slope is positive over the reals. -/
theorem even_conic_slope_chart {Y : K → K} {a β x : K} (ha : a ≠ 0) (hβ : β ≠ 0)
    (hY : Y x ≠ 0) (hsq : Y x^2 = a+β^2*x^2)
    (hY' : HasDerivAt Y (β^2*x/Y x) x) :
    let u (t : K) := Y t+β*t
    let v := u x
    v ≠ 0 ∧ x = (v-a/v)/(2*β) ∧ Y x = (v+a/v)/2 ∧
      HasDerivAt u (β*v/Y x) x := by
  dsimp only
  have hs : (Y x+β*x)*(Y x-β*x) = a := by linear_combination hsq
  have h₀ : Y x+β*x ≠ 0 := by
    intro h
    rw [h, zero_mul] at hs
    exact ha hs.symm
  have hd : a/(Y x+β*x) = Y x-β*x := (div_eq_iff h₀).mpr (by rw [mul_comm]; exact hs.symm)
  refine ⟨h₀, ?_, ?_, ?_⟩
  · rw [hd]; field_simp [hβ]; ring
  · rw [hd]; field_simp; ring
  · have h := hY'.fun_add ((hasDerivAt_id x).const_mul β)
    refine h.congr_deriv ?_
    field_simp [hY]
    ring

/-- When `a < 0` and the root is nonzero real, positive slope is forced, so
there is no extra sign condition on the source variable in this chart. -/
theorem even_conic_negative_intercept_slope_pos {a b x Y : ℝ} (ha : a < 0)
    (hsq : Y^2 = a+b*x^2) : 0 < b := by
  have h : 0 < b*x^2 := by nlinarith [sq_nonneg Y]
  exact pos_of_mul_pos_left h (sq_nonneg x)

end OSR.RubiExtension.Toolkit
