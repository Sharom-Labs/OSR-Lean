module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace OSR.Toolkit

open Filter Set Topology

/-- Integrate through either affine branch of an Euler coordinate. At the fold,
the product factor and the residual derivative vanish, so the derivatives join. -/
theorem hasDerivAt_euler_fold_parts {F J : ℝ → ℝ} {F' u e b r t : ℝ}
    (he : e ≠ 0) (hb : b ^ 2 = e ^ 2)
    (hF : HasDerivAt F F' (u + e*(t-r) + b*|t-r|))
    (hJ : HasDerivAt J ((u + e*(t-r) + b*|t-r| - u) * F') (u + e*(t-r) + b*|t-r|)) :
    HasDerivAt (fun x => (x-r) * F (u + e*(x-r) + b*|x-r|) -
        (2*e)⁻¹ * J (u + e*(x-r) + b*|x-r|)) (F (u + e*(t-r) + b*|t-r|)) t := by
  let Y := fun x : ℝ => u + e*(x-r) + b*|x-r|
  have affine (s : Set ℝ) (q : ℝ) (ht : t ∈ s) (hq : q^2 = e^2)
      (hY : ∀ x ∈ s, Y x = u + (e+q)*(x-r)) :
      HasDerivWithinAt (fun x => (x-r) * F (Y x) - (2*e)⁻¹ * J (Y x)) (F (Y t)) s t := by
    have hL : HasDerivAt (fun x => u + (e+q)*(x-r)) (e+q) t := by
      simpa using (((hasDerivAt_id' t).sub_const r).const_mul (e+q)).const_add u
    have hF' : HasDerivAt F F' (u + (e+q)*(t-r)) := by rwa [← hY t ht]
    have hJ' : HasDerivAt J ((Y t-u)*F') (u + (e+q)*(t-r)) := by rwa [← hY t ht]
    have h := (((hasDerivAt_id' t).sub_const r).fun_mul (HasDerivAt.comp t hF' hL)).fun_sub
      ((HasDerivAt.comp t hJ' hL).const_mul ((2*e)⁻¹))
    have hs : e+q = 0 ∨ e+q = 2*e := by
      have hprod : (e+q) * (e+q-2*e) = 0 := by linear_combination hq
      exact (mul_eq_zero.mp hprod).imp id sub_eq_zero.mp
    apply (h.congr_deriv (g' := F (Y t)) ?_).hasDerivWithinAt.congr_of_mem _ ht
    · simp only [Function.comp_apply, ← hY t ht, one_mul]
      rw [show Y t - u = (e+q)*(t-r) by rw [hY t ht]; ring]
      rcases hs with hs | hs
      · rw [hs]; ring
      · rw [hs]; field_simp; ring
    · intro x hx
      simp only [Function.comp_apply, hY x hx]
  have hl (x : ℝ) (hx : x ∈ Iic r) : Y x = u + (e + -b)*(x-r) := by
    simp only [Y, abs_of_nonpos (sub_nonpos.mpr hx)]; ring
  have hr (x : ℝ) (hx : x ∈ Ici r) : Y x = u + (e+b)*(x-r) := by
    simp only [Y, abs_of_nonneg (sub_nonneg.mpr hx)]; ring
  have hn : (-b)^2 = e^2 := by simpa using hb
  rcases lt_trichotomy t r with h | rfl | h
  · exact (affine _ _ h.le hn hl).hasDerivAt (Iic_mem_nhds h)
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
    exact (affine _ _ le_rfl hn hl).union (affine _ _ le_rfl hb hr)
  · exact (affine _ _ h.le hb hr).hasDerivAt (Ici_mem_nhds h)

end OSR.Toolkit
