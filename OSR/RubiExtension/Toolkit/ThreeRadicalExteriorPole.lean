module

public import OSR.Heads.EllipticPi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace OSR.RubiExtension.Toolkit

open OSR.Heads

/-- One positive intercept and a negative intercept whose branch lies below
or at the real evaluation point in `x²`. The other factor is positive at
that branch. `√W/x` signs the amplitude on both components. The Pi
characteristic is at the image of infinity. -/
theorem real_three_radical_exterior_pole {a b c d e f x : ℝ}
    (ha : 0 < a) (hM : 0 < c*f-e*d) (he : e < 0)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < e+f*x^2) :
    let L := f-e*(b/a)
    let M := c*f-e*d
    let w (t : ℝ) := Real.sqrt (e+f*t^2)/(Real.sqrt L*t)
    0 < L ∧ 0 < M ∧ 0 < f ∧ x ≠ 0 ∧ -1 < w x ∧ w x < 1 ∧
      RealEllipticPiDomain (L/f) (Real.arcsin (w x)) (c*L/M) ∧
      HasDerivAt (fun t => (-e/f)*realEllipticPi (L/f) (Real.arcsin (w t)) (c*L/M)/
        (Real.sqrt a*Real.sqrt M))
        (x^2/(Real.sqrt (a+b*x^2)*Real.sqrt (c+d*x^2)*Real.sqrt (e+f*x^2))) x := by
  intro L M w
  let U := a+b*x^2
  let V := c+d*x^2
  let W := e+f*x^2
  let s := Real.sqrt
  have hx : x ≠ 0 := by intro h; have := hW; rw [h] at this; simp at this; linarith
  have hx₂ := sq_pos_of_ne_zero hx
  have hf : 0 < f := pos_of_mul_pos_left (show 0 < f*x^2 by linarith) hx₂.le
  have identity (A B : ℝ) (hA : A ≠ 0) :
      (f-e*(B/A))*x^2 = W+(-e/A)*(A+B*x^2) := by
    dsimp [W]; field_simp [hA]; ring
  have hL₀ := identity a b ha.ne'
  have hM₀ : M*x^2-c*W = (-e)*V := by dsimp [M,W,V]; ring
  have hp : 0 < -e := neg_pos.mpr he
  have hL : 0 < L := pos_of_mul_pos_left (hL₀.symm ▸ add_pos hW (mul_pos (div_pos hp ha) hU)) hx₂.le
  change 0 < M at hM
  have nL := (Real.sqrt_pos.mpr hL).ne'
  have nM := (Real.sqrt_pos.mpr hM).ne'
  have nW := (Real.sqrt_pos.mpr hW).ne'
  have eL : s L^2 = L := Real.sq_sqrt hL.le
  have eW : s W^2 = W := Real.sq_sqrt hW.le
  have eu : w x^2 = W/(L*x^2) := by dsimp only [w]; rw [div_pow,mul_pow,eL,eW]
  change L*x^2 = W+(-e/a)*U at hL₀
  have h₁ : 1-w x^2 = (-e)*U/(a*L*x^2) := by
    rw [eu, show 1-W/(L*x^2) = (L*x^2-W)/(L*x^2) by field_simp [hL.ne',hx]]
    rw [show L*x^2-W = (-e/a)*U by linarith only [hL₀]]; field_simp [ha.ne',hL.ne',hx]
  have h₂ : 1-(c*L/M)*w x^2 = (-e)*V/(M*x^2) := by
    rw [eu, show 1-(c*L/M)*(W/(L*x^2)) = (M*x^2-c*W)/(M*x^2) by field_simp [hL.ne',hM.ne',hx], hM₀]
  have h₃ : 1-(L/f)*w x^2 = (-e)/(f*x^2) := by
    rw [eu]; field_simp [hL.ne',hf.ne',hx]; dsimp [W]; ring
  have h₁p : 0 < 1-w x^2 := h₁ ▸ div_pos (mul_pos hp hU) (mul_pos (mul_pos ha hL) hx₂)
  have h₂p : 0 < 1-(c*L/M)*w x^2 := h₂ ▸ div_pos (mul_pos hp hV) (mul_pos hM hx₂)
  have hw : -1 < w x ∧ w x < 1 :=
    abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp (sub_pos.mp h₁p))
  have hs := Real.sin_arcsin hw.1.le hw.2.le
  have hleft := Real.neg_pi_div_two_lt_arcsin.mpr hw.1
  have hright := Real.arcsin_lt_pi_div_two.mpr hw.2
  have hdom : RealEllipticPiDomain (L/f) (Real.arcsin (w x)) (c*L/M) := by
    refine ⟨realEllipticDomain_of_abs_le hleft.le hright.le (by rw [hs]; exact h₂p), ?_,
      fun _ => abs_lt.mpr ⟨hleft,hright⟩⟩
    rw [hs,h₃]
    exact (div_pos hp (mul_pos hf hx₂)).ne'
  have line : HasDerivAt (fun t : ℝ => e+f*t^2) (2*f*x) x := by
    convert (((hasDerivAt_id x).fun_pow 2).const_mul f).const_add e using 1
    · rfl
    · simp [id_eq]; ring
  have dw : HasDerivAt w ((-e)/(s L*x^2*s W)) x := by
    refine (((Real.hasDerivAt_sqrt hW.ne').comp x line).fun_div
      ((hasDerivAt_id x).const_mul (s L)) (mul_ne_zero nL hx)).congr_deriv ?_
    simp only [Function.comp_apply,id_eq,mul_one]
    change (1/(2*s W)*(2*f*x)*(s L*x)-s W*s L)/(s L*x)^2 = _
    field_simp [nL,nW,hx]
    rw [eW]
    dsimp [W]
    ring
  have rad (p q R : ℝ) (hp' : 0 < p) (hq : 0 < q) (hR : 0 < R) :
      s ((-e)*R/(p*q*x^2)) = s (-e)*s R/(s p*s q*|x|) := by
    dsimp [s]
    rw [Real.sqrt_div (mul_nonneg hp.le hR.le), Real.sqrt_mul hp.le,
      Real.sqrt_mul (mul_nonneg hp'.le hq.le), Real.sqrt_mul hp'.le,Real.sqrt_sq_eq_abs]
  have r1 := rad a L U ha hL hU
  have r2 : s ((-e)*V/(M*x^2)) = s (-e)*s V/(s M*|x|) := by
    simpa [s] using rad 1 M V zero_lt_one hM hV
  refine ⟨hL,hM,hf,hx,hw.1,hw.2,hdom,?_⟩
  refine (((((hasDerivAt_realEllipticPi hdom).comp x
    ((Real.hasDerivAt_arcsin hw.1.ne' hw.2.ne).comp x dw)).const_mul (-e/f)).div_const
      (s a*s M))).congr_deriv ?_
  change (-e/f)*(((1-(L/f)*Real.sin (Real.arcsin (w x))^2)*s (1-(c*L/M)*Real.sin (Real.arcsin (w x))^2))⁻¹*
      ((1/s (1-w x^2))*((-e)/(s L*x^2*s W))))/(s a*s M) = x^2/(s U*s V*s W)
  rw [hs,h₁,h₂,h₃,r1,r2]
  field_simp [nL,nM,nW,hx,hf.ne',he.ne,(Real.sqrt_pos.mpr hp).ne',
    (Real.sqrt_pos.mpr ha).ne',(Real.sqrt_pos.mpr hU).ne',
    (Real.sqrt_pos.mpr hV).ne', abs_ne_zero.mpr hx]
  rw [sq_abs, show s (-e)^2 = -e from Real.sq_sqrt hp.le]
  dsimp only [s,U,V,W] at *
  field_simp [nL,nM,nW,he.ne,(Real.sqrt_pos.mpr ha).ne',
    (Real.sqrt_pos.mpr hU).ne', (Real.sqrt_pos.mpr hV).ne']

end OSR.RubiExtension.Toolkit
