module

public import OSR.Heads.EllipticE
public import OSR.Toolkit.EllipticFoldedArctanQuartic
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section

/-! # Real elliptic primitive for a weighted positive-leading quartic

With weight `d (1 − q²x²)`, only `EllipticE` and an algebraic correction are needed.
The folded angle works on all components where the quartic is positive.
-/

namespace OSR.Toolkit

open OSR.Heads

private theorem hasDerivAt_folded_quartic_algebraic {a b c q t : ℝ} (ha : 0 < a)
    (hc : c = a * q ^ 4) (hA : 0 < a + b * t ^ 2 + c * t ^ 4) :
    let A := fun x : ℝ => a + b * x ^ 2 + c * x ^ 4
    let U := fun x : ℝ => 1 + (q * x) ^ 2
    let V := A t / (a * U t ^ 2)
    HasDerivAt (fun x => x * √(A x) / (a * U x)) ((2 * V - (1 - (q * t) ^ 2)) / √(A t)) t := by
  let A := fun x : ℝ => a + b * x ^ 2 + c * x ^ 4
  let U := fun x : ℝ => 1 + (q * x) ^ 2
  have dI := hasDerivAt_id' t
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t :=
    ((((dI.fun_pow 2).const_mul b).const_add a).fun_add ((dI.fun_pow 4).const_mul c)).congr_deriv (by simp; ring)
  have dU : HasDerivAt U (2 * q ^ 2 * t) t :=
    (((dI.const_mul q).fun_pow 2).const_add 1).congr_deriv (by simp; ring)
  have dS := (Real.hasDerivAt_sqrt hA.ne').comp t dA
  have hU : U t ≠ 0 := by dsimp only [U]; positivity
  change HasDerivAt (fun x => x * √(A x) / (a * U x))
    ((2 * (A t / (a * U t ^ 2)) - (1 - (q * t) ^ 2)) / √(A t)) t
  refine ((dI.fun_mul dS).div (dU.const_mul a) (mul_ne_zero ha.ne' hU)).congr_deriv ?_
  have hs := (Real.sqrt_pos.2 hA).ne'
  have hss := Real.sq_sqrt hA.le
  change √(A t) ≠ 0 at hs
  change √(A t) ^ 2 = A t at hss
  generalize hs' : √(A t) = s at *
  generalize hu' : U t = u at *
  field_simp [ha.ne', hU, hs]
  simp only [Function.comp_apply, hs']
  rw [show s * 2 * s = s ^ 2 * 2 by ring, show s * t ^ 2 * 2 ^ 2 * s * q ^ 2 = s ^ 2 * (t ^ 2 * 2 ^ 2 * q ^ 2) by ring, hss, ← hu']
  dsimp [A, U]
  rw [hc]
  ring

/-- A real second-kind primitive for the quartic weighted by `d (1 − q²x²)`. -/
theorem hasDerivAt_elliptic_folded_arctan_weighted_quartic {a b c d q m t : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hm : 1 < m) (hc : c = a * q ^ 4)
    (hA : 0 < a + b * t ^ 2 + c * t ^ 4)
    (hfac : a + b * t ^ 2 + c * t ^ 4 = a * ((1 + (q * t) ^ 2) ^ 2 - 4 * m * (q * t) ^ 2)) :
    let A := fun x : ℝ => a + b * x ^ 2 + c * x ^ 4
    let U := fun x : ℝ => 1 + (q * x) ^ 2
    let φ := fun x : ℝ => Real.arctan (2 * (q * x) / (1 - (q * x) ^ 2))
    HasDerivAt (fun x => d / (q * √a) * realEllipticE (φ x) m - d * (x * √(A x) / (a * U x)))
      (d * (1 - (q * t) ^ 2) / √(A t)) t := by
  have dE := (hasDerivAt_elliptic_folded_arctan_quartic ha hq hm hA hfac).2.2.2
  have dS := hasDerivAt_folded_quartic_algebraic ha hc hA
  refine ((dE.const_mul _).sub (dS.const_mul d)).congr_deriv ?_
  dsimp only
  have hS := (Real.sqrt_pos.2 hA).ne'
  have hsa := (Real.sqrt_pos.2 ha).ne'
  have hU : 1 + (q * t) ^ 2 ≠ 0 := by positivity
  have hs := Real.sq_sqrt hA.le
  have hass := Real.sq_sqrt ha.le
  generalize √(a + b * t ^ 2 + c * t ^ 4) = s at *
  generalize √a = r at *
  generalize 1 + (q * t) ^ 2 = u at *
  field_simp [hS, hsa, hU, ha.ne', hq.ne']
  linear_combination 2 * d * (a * hs - (a + b * t ^ 2 + c * t ^ 4) * hass)

end OSR.Toolkit
