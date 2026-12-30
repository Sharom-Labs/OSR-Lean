module

public import OSR.RubiExtension.Chapter04.Section04_07.LocalPrimitives
public import OSR.RubiExtension.Chapter04.Section04_07.PairedPowerRecurrences
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import OSR.RubiExtension.Chapter04.Section04_07.TerminalPrimitives

@[expose] public section

/-! # One-angle terminals for real and complex circular and hyperbolic powers -/

namespace OSR.RubiExtension

open Filter Topology

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

omit [CharZero K] in
private theorem sec_of_square_root (P : AnglePair K) (hS : ∀ x, HasDerivAt P.S (P.C x) x)
    (hC : ∀ x, HasDerivAt P.C (-P.k * P.S x) x) (hlog : HasLocalLog K)
    (l : K) (hl : l^2 = P.k) (hk : P.k ≠ 0) (x : K) (hx : P.C x ≠ 0) :
    LocalPrimitive (fun y => (P.C y)⁻¹) x := by
  let f (y : K) := (1+l*P.S y) / P.C y
  have hh : l ≠ 0 := fun e => hk (by simp [← hl, e])
  have nonzero (y : K) (hy : P.C y ≠ 0) : 1+l*P.S y ≠ 0 := by
    intro he
    have e : (1+l*P.S y)*(1-l*P.S y) = P.C y ^ 2 := by
      linear_combination -(P.S y)^2*hl - P.unit y
    exact (pow_ne_zero 2 hy) (by rw [← e, he, zero_mul])
  have hc := (hC x).continuousAt.eventually_ne hx
  let fd (y : K) := l * f y / P.C y
  have hd : ∀ᶠ y in 𝓝 x, HasDerivAt f (fd y) y := hc.mono fun y hy => by
    have hh' := (((hS y).const_mul l).const_add 1).div (hC y) hy
    convert hh' using 1
    dsimp only [fd, f]
    field_simp [hy]
    have e : P.C y ^ 2 + l^2 * P.S y ^ 2 = 1 := by rw [hl]; exact P.unit y
    linear_combination -l*e + (P.S y + l * P.S y ^ 2)*hl
  refine ((hlog f fd x (div_ne_zero (nonzero x hx) hx) hd).const_mul l⁻¹).congr
    (hc.mono fun y hy => ?_)
  dsimp only [fd]
  have hf : f y ≠ 0 := div_ne_zero (nonzero y hy) hy
  field_simp [hh, hy, hf]

/-- Derivative data and an elementary integration algorithm for a given pair. -/
structure AngleCalculus (P : AnglePair K) : Prop where
  sinDeriv : ∀ x, HasDerivAt P.S (P.C x) x
  cosDeriv : ∀ x, HasDerivAt P.C (-P.k * P.S x) x
  k_ne : P.k ≠ 0
  log : HasLocalLog K
  secant : ∀ x, P.C x ≠ 0 → LocalPrimitive (fun y => (P.C y)⁻¹) x

/-- Complete one-angle integration with integer orders, by the recurrences
and the elementary terminal formulas. -/
theorem AngleCalculus.integrate {P : AnglePair K} (A : AngleCalculus P) (m n : ℤ) (x : K)
    (hm : PowerRegular (P.S x) m) (hn : PowerRegular (P.C x) n) :
    LocalPrimitive (P.pairedPower m n) x :=
  P.one_angle_reduction A.sinDeriv A.cosDeriv A.k_ne
    (P.terminal_primitive A.sinDeriv A.cosDeriv A.k_ne A.log A.secant) m n x hm hn

theorem circularReal_calculus : AngleCalculus circularReal := by
  have hC (x : ℝ) : HasDerivAt circularReal.C (-circularReal.k * circularReal.S x) x := by
    simpa [circularReal] using Real.hasDerivAt_cos x
  have hk : circularReal.k ≠ 0 := one_ne_zero
  exact ⟨Real.hasDerivAt_sin, hC, hk, hasLocalLog_real,
    sec_of_square_root circularReal Real.hasDerivAt_sin hC hasLocalLog_real 1 (one_pow 2) hk⟩

theorem circularComplex_calculus : AngleCalculus circularComplex := by
  have hC (x : ℂ) : HasDerivAt circularComplex.C (-circularComplex.k * circularComplex.S x) x := by
    simpa [circularComplex] using Complex.hasDerivAt_cos x
  have hk : circularComplex.k ≠ 0 := one_ne_zero
  exact ⟨Complex.hasDerivAt_sin, hC, hk, hasLocalLog_complex,
    sec_of_square_root circularComplex Complex.hasDerivAt_sin hC hasLocalLog_complex 1 (one_pow 2) hk⟩

theorem hyperbolicReal_calculus : AngleCalculus hyperbolicReal := by
  refine ⟨Real.hasDerivAt_sinh, fun x => ?_, neg_ne_zero.mpr one_ne_zero, hasLocalLog_real, fun x _ => ?_⟩
  · simpa [hyperbolicReal] using Real.hasDerivAt_cosh x
  · refine ⟨fun y => Real.arctan (Real.sinh y), Eventually.of_forall fun y => ?_⟩
    change HasDerivAt _ (Real.cosh y)⁻¹ y
    have h := (Real.hasDerivAt_arctan' (Real.sinh y)).comp y (Real.hasDerivAt_sinh y)
    rw [add_comm 1, ← Real.cosh_sq, pow_two, mul_inv, mul_assoc, inv_mul_cancel₀ (Real.cosh_pos y).ne', mul_one] at h
    exact h

theorem hyperbolicComplex_calculus : AngleCalculus hyperbolicComplex := by
  have hC (x : ℂ) : HasDerivAt hyperbolicComplex.C (-hyperbolicComplex.k * hyperbolicComplex.S x) x := by
    simpa [hyperbolicComplex] using Complex.hasDerivAt_cosh x
  have hk : hyperbolicComplex.k ≠ 0 := neg_ne_zero.mpr one_ne_zero
  exact ⟨Complex.hasDerivAt_sinh, hC, hk, hasLocalLog_complex,
    sec_of_square_root hyperbolicComplex Complex.hasDerivAt_sinh hC hasLocalLog_complex Complex.I Complex.I_sq hk⟩

end OSR.RubiExtension
