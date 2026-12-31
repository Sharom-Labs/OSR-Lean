import OSR.RubiExtension.Toolkit.RationalIntegral
import OSR.RubiExtension.Chapter01.Section01_02_02_04.FactorExample
import Mathlib.Tactic.Ring

namespace OSR.RubiExtension.Trinomials

open Toolkit

section SquareSubstitution

open Polynomial

private noncomputable def squareNumerator {K : Type*} [Field K] (A B : K) : Polynomial K := C A + C B * X

private noncomputable def squareDenominator {K : Type*} [Field K] (a b c : K) : Polynomial K :=
  X ^ 2 * (C a + C b * X + C c * X ^ 2) ^ 2

private theorem square_denominator_eval {K : Type*} [Field K] (a b c x : K) :
    (squareDenominator a b c).eval (x ^ 2) = x ^ 4 * (a + b * x ^ 2 + c * x ^ 4) ^ 2 := by
  simp only [squareDenominator, eval_mul, eval_pow, eval_X, eval_add, eval_C]
  ring

private theorem square_primitive_pullback {K : Type*} [NontriviallyNormedField K] [CharZero K]
    {A B a b c x : K} (hx : x ≠ 0) {F : K → K}
    (hF : HasDerivAt F ((squareNumerator A B).eval (x ^ 2) /
      (squareDenominator a b c).eval (x ^ 2)) (x ^ 2)) :
    HasDerivAt (fun v => F (v ^ 2) / 2) ((A + B * x ^ 2) / (x ^ 3 * (a + b * x ^ 2 + c * x ^ 4) ^ 2)) x := by
  have h := (hF.comp x (hasDerivAt_pow 2 x)).div_const 2
  refine h.congr_deriv ?_
  rw [square_denominator_eval]
  simp only [squareNumerator, eval_add, eval_C, eval_mul, eval_X, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hx]

/-- At every regular real point of 38659, the square substitution feeds the
shared rational terminal, which keeps any irreducible quadratic whole. -/
theorem rational_square_handoff_real {A B a b c x : ℝ} (hx : x ≠ 0)
    (hT : a + b * x ^ 2 + c * x ^ 4 ≠ 0) :
    ∃ F : ℝ → ℝ, HasDerivAt F ((A + B * x ^ 2) / (x ^ 3 * (a + b * x ^ 2 + c * x ^ 4) ^ 2)) x := by
  obtain ⟨F, hF⟩ := real_rational_integral (squareNumerator A B) (squareDenominator a b c)
    (x := x ^ 2) (by rw [square_denominator_eval]; exact mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hT))
  exact ⟨_, square_primitive_pullback hx hF⟩

/-- The complex square handoff uses the separate rational theorem with
locally based logarithms at the complex poles. -/
theorem rational_square_handoff_complex {A B a b c x : ℂ} (hx : x ≠ 0)
    (hT : a + b * x ^ 2 + c * x ^ 4 ≠ 0) :
    ∃ F : ℂ → ℂ, HasDerivAt F ((A + B * x ^ 2) / (x ^ 3 * (a + b * x ^ 2 + c * x ^ 4) ^ 2)) x := by
  obtain ⟨F, hF⟩ := complex_rational_integral (squareNumerator A B) (squareDenominator a b c)
    (x := x ^ 2) (by rw [square_denominator_eval]; exact mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hT))
  exact ⟨_, square_primitive_pullback hx hF⟩

end SquareSubstitution

/-- Work problem 38659 with `T(u)=1+u²`: the released square substitution
feeds the rational terminal. The quadratic pole is kept whole. -/
theorem worked_rational_handoff (A B : ℝ) :
    ∃ F : ℝ → ℝ, ∀ x ≠ 0,
      HasDerivAt F ((A + B * x ^ 2) / (x ^ 3 * (1 + x ^ 4) ^ 2)) x := by
  obtain ⟨G, hG⟩ := rational_irreducible_quadratic (a := 1) (b := 0) (c := 1)
    (by norm_num) (by norm_num) 0 (-B) (-A)
  obtain ⟨H, hH⟩ := rational_irreducible_quadratic (a := 1) (b := 0) (c := 1)
    (by norm_num) (by norm_num) 1 (-B) (-A)
  refine ⟨fun x => (-A / (x ^ 2) + B * Real.log (x ^ 2) + G (x ^ 2) + H (x ^ 2)) / 2, ?_⟩
  intro x hx
  let u := x ^ 2
  have hu : u ≠ 0 := pow_ne_zero _ hx
  have hZ₁ : HasDerivAt (fun t : ℝ => B * Real.log t) (B / u) u := by
    have h := (rational_simple_pole_real (z := 0) hu).const_mul B
    simpa only [sub_zero, div_eq_mul_inv] using h
  have hZ₂ : HasDerivAt (fun t : ℝ => -A / t) (A / u ^ 2) u := by
    have h := (rational_higher_pole (K := ℝ) (z := 0) hu 0).const_mul A
    convert h using 1
    · funext t
      simp [div_eq_mul_inv, mul_comm]
    · rw [div_eq_mul_inv, inv_pow]
      simp
  have h := (((hZ₂.fun_add hZ₁).fun_add (hG u)).fun_add (hH u)).div_const 2
  refine (h.comp x (hasDerivAt_pow 2 x)).congr_deriv ?_
  dsimp [u]
  have hn : x ^ 4 + 1 ≠ 0 := by positivity
  have hn' : 1 + x ^ 4 ≠ 0 := by positivity
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring]
  field_simp [hx, hn, hn']; ring

/-- The two real-root quadratics in the Euler residual for 38135.
The four linear-pole terms are instances of the shared terminal. -/
private theorem worked_euler_split (sign simple : ℝ) :
    ∃ F : ℝ → ℝ, ∀ u : ℝ, u ^ 2 - 2 ≠ 0 →
      HasDerivAt F ((sign * u - 1) / (4 * (u ^ 2 - 2) ^ 2) + simple / (u ^ 2 - 2)) u := by
  let s := Real.sqrt 2
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₀ : s ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  let A := (sign / (4 * s) - 1 / (4 * s ^ 2)) / 4
  let B := (-sign / (4 * s) - 1 / (4 * s ^ 2)) / 4
  let C := (1 / (8 * s ^ 2) + simple) / (2 * s)
  refine ⟨fun u => A * (-(u - s)⁻¹) + B * (-(u - (-s))⁻¹) +
    C * (Real.log |u - s| - Real.log |u - (-s)|), ?_⟩
  intro u hu
  have h1 : u ≠ s := fun h => hu (by rw [h, hs, sub_self])
  have h2 : u ≠ -s := fun h => hu (by rw [h, neg_sq, hs, sub_self])
  have hA := (rational_higher_pole (K := ℝ) h1 0).const_mul A
  have hB := (rational_higher_pole (K := ℝ) h2 0).const_mul B
  have hC := ((rational_simple_pole_real h1).fun_sub (rational_simple_pole_real h2)).const_mul C
  have h := (hA.fun_add hB).fun_add hC
  convert h using 1
  · funext u
    simp; ring
  · simp only [Nat.zero_add, Nat.reduceAdd, zpow_neg, zpow_natCast, pow_one]
    have hD : u ^ 2 - 2 = (u - s) * (u - (-s)) := by linear_combination hs
    rw [hD]
    dsimp only [A, B, C]
    field_simp [hs₀, sub_ne_zero.mpr h1, sub_ne_zero.mpr h2]
    ring

set_option maxHeartbeats 500000 in
/-- A complete primitive for the real instance of work problem 38135
with `a=d=e=1`, `c=-1`. The Euler residual has four real simple/double
poles and one irreducible quadratic (up to order four). -/
theorem worked_factor_rational_terminal :
    ∃ F : ℝ → ℝ, ∀ x : ℝ, 1 - x ^ 4 ≠ 0 →
      HasDerivAt F (1 / (Real.sqrt (1 + x ^ 2) * (1 - x ^ 4) ^ 2)) x := by
  obtain ⟨F, hF⟩ := worked_euler_split 1 (-1 / 2)
  obtain ⟨G, hG⟩ := worked_euler_split (-1) (-1 / 2)
  obtain ⟨R₁, h₁⟩ := rational_irreducible_quadratic (a := 1) (b := 0) (c := 1)
    (by norm_num) (by norm_num) 0 0 (-1)
  obtain ⟨R₂, h₂⟩ := rational_irreducible_quadratic (a := 1) (b := 0) (c := 1)
    (by norm_num) (by norm_num) 1 0 4
  obtain ⟨R₃, h₃⟩ := rational_irreducible_quadratic (a := 1) (b := 0) (c := 1)
    (by norm_num) (by norm_num) 2 0 (-6)
  obtain ⟨R₄, h₄⟩ := rational_irreducible_quadratic (a := 1) (b := 0) (c := 1)
    (by norm_num) (by norm_num) 3 0 4
  let Y (x : ℝ) := Real.sqrt (1 + x ^ 2)
  let z (x : ℝ) := x / (Y x + 1)
  refine ⟨fun x => let u := z x; F (u + 1) + G (u - 1) + R₁ u + R₂ u + R₃ u + R₄ u, ?_⟩
  intro x hx
  let u := z x
  let D := 1 - u ^ 2
  let P := D ^ 4 - 16 * u ^ 4
  have hPos : 0 < 1 + x ^ 2 := by positivity
  have hy : 0 < Y x := Real.sqrt_pos.2 hPos
  have hY : HasDerivAt Y (1 * x / Y x) x := by
    refine (((hasDerivAt_pow 2 x).const_add 1).sqrt hPos.ne').congr_deriv ?_
    simp only [Y, Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul]
    ring
  obtain ⟨hz, hD, hP, hk⟩ := factor_example_euler (a := 1) (c := -1) (d := 1) (e := 1) (b := 1)
    (by norm_num) one_ne_zero (by simpa using Real.sq_sqrt hPos.le) hy.ne' (by positivity) hY
  simp only [one_mul, mul_one, one_pow, mul_neg, neg_mul, ← sub_eq_add_neg] at hz hD hP hk
  have hp : P ≠ 0 := by
    change P = D ^ 4 * (1 - x ^ 4) at hP
    rw [hP]
    exact mul_ne_zero (pow_ne_zero _ hD) hx
  have hh : P = ((u + 1) ^ 2 - 2) * ((u - 1) ^ 2 - 2) * (u ^ 2 + 1) ^ 2 := by
    dsimp only [P, D]
    ring
  have hq₁ : (u + 1) ^ 2 - 2 ≠ 0 := fun h => hp (by rw [hh, h, zero_mul, zero_mul])
  have hq₂ : (u - 1) ^ 2 - 2 ≠ 0 := fun h => hp (by rw [hh, h, mul_zero, zero_mul])
  have H₁ := (hF _ hq₁).comp u ((hasDerivAt_id u).add_const 1)
  have H₂ := (hG _ hq₂).comp u ((hasDerivAt_id u).sub_const 1)
  have H := ((((H₁.fun_add H₂).fun_add (h₁ u)).fun_add (h₂ u)).fun_add (h₃ u)).fun_add (h₄ u)
  have hR : HasDerivAt (fun v => F (v + 1) + G (v - 1) + R₁ v + R₂ v + R₃ v + R₄ v)
      (2 * D ^ 7 / P ^ 2) u := by
    refine H.congr_deriv ?_
    simp only [Function.id_def, mul_one, zero_mul, zero_add, one_mul, Nat.reduceAdd]
    rw [hh]
    have hpos : u ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hq₁, hq₂, hpos]
    dsimp only [D]
    ring
  exact (hR.comp x hz).congr_deriv hk

set_option maxHeartbeats 500000 in
/-- Work problem 37791 with `a=c=d=e=1` in the printed form. The
unweighted finite conic residual has only real linear poles. -/
theorem worked_unweighted_conic_terminal :
    ∃ F : ℝ → ℝ, ∀ x : ℝ, 1 - x ^ 4 ≠ 0 →
      HasDerivAt F (Real.sqrt (1 + x ^ 2) ^ 5 / (1 - x ^ 4) ^ 2) x := by
  obtain ⟨F, hF⟩ := worked_euler_split 1 (-1 / 8)
  obtain ⟨G, hG⟩ := worked_euler_split (-1) (-1 / 8)
  let Y (x : ℝ) := Real.sqrt (1 + x ^ 2)
  let z (x : ℝ) := x / (Y x + 1)
  refine ⟨fun x => 8 * (F (z x + 1) + G (z x - 1)), ?_⟩
  intro x hx
  let u := z x
  let D := 1 - u ^ 2
  let P := D ^ 4 - 16 * u ^ 4
  let Qplus := (u + 1) ^ 2 - 2
  let Qminus := (u - 1) ^ 2 - 2
  let S := 1 + u ^ 2
  have hPos : 0 < 1 + x ^ 2 := by positivity
  have hy : 0 < Y x := Real.sqrt_pos.2 hPos
  have hy₂ : Y x ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hPos.le
  have hY : HasDerivAt Y (1 * x / Y x) x := by
    refine (((hasDerivAt_pow 2 x).const_add 1).sqrt hPos.ne').congr_deriv ?_
    simp only [Y, Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul]
    ring
  obtain ⟨hz, hD, hP, hk⟩ := factor_example_euler (a := 1) (c := -1) (d := 1) (e := 1) (b := 1)
    (by norm_num) one_ne_zero (by simpa using hy₂) hy.ne' (by positivity) hY
  simp only [one_mul, mul_one, one_pow, mul_neg, neg_mul, ← sub_eq_add_neg] at hz hD hP hk
  change P = D ^ 4 * (1 - x ^ 4) at hP
  change D ≠ 0 at hD
  have hp : P ≠ 0 := hP ▸ (mul_ne_zero (pow_ne_zero _ hD) hx)
  have hh : P = Qplus * Qminus * S ^ 2 := by
    dsimp only [P, D, Qplus, Qminus, S]
    ring
  have hq₁ : Qplus ≠ 0 := fun h => hp (by rw [hh, h, zero_mul, zero_mul])
  have hq₂ : Qminus ≠ 0 := fun h => hp (by rw [hh, h, mul_zero, zero_mul])
  have H₁ := (hF _ hq₁).comp u ((hasDerivAt_id u).add_const 1)
  have H₂ := (hG _ hq₂).comp u ((hasDerivAt_id u).sub_const 1)
  have hR : HasDerivAt (fun v => 8 * (F (v + 1) + G (v - 1)))
      (2 * D * S ^ 2 / (Qplus * Qminus) ^ 2) u := by
    refine ((H₁.fun_add H₂).const_mul 8).congr_deriv ?_
    simp only [Function.id_def, mul_one, one_mul]
    change 8 * (((u + 1) - 1) / (4 * Qplus ^ 2) + (-1 / 8) / Qplus + (
      ((-1 : ℝ) * (u - 1) - 1) / (4 * Qminus ^ 2) + (-1 / 8) / Qminus)) = _
    field_simp [hq₁, hq₂]
    dsimp only [D, S, Qplus, Qminus]
    ring
  have hS : S = Y x * D := by
    have hden : Y x + 1 ≠ 0 := by positivity
    dsimp only [S, D, u, z]
    field_simp [hden]
    linear_combination -(Y x + 1) * hy₂
  refine (hR.comp x hz).congr_deriv ?_
  change 2 * D * S ^ 2 / (Qplus * Qminus) ^ 2 * (D / (2 * Y x)) = _
  change _ = Y x ^ 5 / (1 - x ^ 4) ^ 2
  change 2 * D ^ 7 / P ^ 2 * (D / (2 * Y x)) = 1 / (Y x * (1 - x ^ 4) ^ 2) at hk
  rw [hh] at hk
  have hrel : 2 * D * S ^ 2 / (Qplus * Qminus) ^ 2 = (Y x) ^ 6 * (2 * D ^ 7 / (Qplus * Qminus * S ^ 2) ^ 2) := by
    rw [hS]
    field_simp [hq₁, hq₂, hD, hy.ne']
  rw [hrel, mul_assoc, hk]
  field_simp [hx, hy.ne']

end OSR.RubiExtension.Trinomials
