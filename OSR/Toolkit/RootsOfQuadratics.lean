module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import OSR.Core.Calculus
import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Derivatives and factors of square roots of quadratics. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open Filter Topology

/-- Differentiate the two residuals of the square-root reduction without dividing by the scale. -/
theorem hasDerivAt_sqrt_mul_power_by_parts (R P Φ Ψ : ℝ→ℝ) (D L k n B t:ℝ)
    (hr:R t≠0) (sq:(R t)^2=1+L*t^2)
    (r:HasDerivAt R (L*t/R t) t) (p:HasDerivAt P (k*n*B/R t) t)
    (s1:HasDerivAt Φ (t*B) t) (s2:HasDerivAt Ψ (P t/R t) t) :
    HasDerivAt (fun z=> z*(D*R z)*P z/2-(k*n/2*D)*Φ z+(1/2*D)*Ψ z)
      (D*R t*P t) t := by
  have h := ((((hasDerivAt_id' t).mul (r.const_mul D)).mul p).div_const 2).sub (s1.const_mul (k*n/2*D))
  apply (h.add (s2.const_mul (1/2*D))).congr_deriv
  simp only [Pi.mul_apply]
  field_simp [hr]
  linear_combination -(D*P t)*sq

theorem sqrt_quadratic_eq_sqrt_mul_sqrt_one_add (d L e : ℝ) (hd:0≤d) (ee:e=d*L) (z:ℝ) :
    Real.sqrt (d+e*z^2)=Real.sqrt d*Real.sqrt (1+L*z^2) := by
  rw [←Real.sqrt_mul hd,ee]
  congr 1
  ring

theorem hasDerivAt_sqrt_one_add_mul_sq (L t:ℝ) (pos:0<1+L*t^2) :
    HasDerivAt (fun z=>Real.sqrt (1+L*z^2)) (L*t/Real.sqrt (1+L*t^2)) t := by
  apply ((((hasDerivAt_pow 2 t).const_mul L).const_add 1).sqrt pos.ne').congr_deriv
  ring

theorem sqrt_quadratic_eq_sqrt_mul_sqrt (C d D L e :ℝ) (hD:0≤D) (q:d=D*C) (ee:e=D*L) (z:ℝ) :
    Real.sqrt (d+e*z^2)=Real.sqrt D*Real.sqrt (C+L*z^2) := by
  rw [←Real.sqrt_mul hD,q,ee];congr 1;ring

theorem hasDerivAt_sqrt_const_add_mul_sq (C L t:ℝ) (pos:0<C+L*t^2) :
    HasDerivAt (fun z=>Real.sqrt (C+L*z^2)) (L*t/Real.sqrt (C+L*t^2)) t := by
  apply ((((hasDerivAt_pow 2 t).const_mul L).const_add C).sqrt pos.ne').congr_deriv
  ring

/-- Differentiate the weighted square-root recursion; M1 encodes the raised monomial. -/
theorem hasDerivAt_monomial_mul_sqrt_mul_power_recurrence (R P M1 Φ Ψ : ℝ→ℝ) (D L k n B f m W t:ℝ)
    (hr:R t≠0) (hf:f≠0) (hm:m+1≠0)
    (r:HasDerivAt R (L*t/R t) t) (p:HasDerivAt P (k*n*B/R t) t)
    (w:HasDerivAt M1 ((m+1)*W*f) t)
    (s1:HasDerivAt Φ (M1 t*B) t) (s2:HasDerivAt Ψ ((M1 t*(f*t))*P t/R t) t) :
    HasDerivAt (fun z=> M1 z*(D*R z)*P z/(f*(m+1))-
      (k*n/(f*(m+1))*D)*Φ z-(L/(f^2*(m+1))*D)*Ψ z) (W*(D*R t)*P t) t := by
  have E := (((w.mul (r.const_mul D)).mul p).div_const (f*(m+1))).sub (s1.const_mul (k*n/(f*(m+1))*D))
  apply (E.sub (s2.const_mul (L/(f^2*(m+1))*D))).congr_deriv
  simp only [Pi.mul_apply]
  field_simp [hr,hf,hm]
  ring

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus

theorem hasDerivAt_sqrt_ratio_zero_of_proportional (a b d e t : ℝ) (h : b*d-a*e=0)
    (p : 0 < a+b*t^2) (q : 0 < d+e*t^2) :
    HasDerivAt (fun x : ℝ => Real.sqrt (a+b*x^2)*(Real.sqrt (d+e*x^2))⁻¹) 0 t := by
  have rt (A B : ℝ) (pos : 0 < A+B*t^2) :
      HasDerivAt (fun x : ℝ => Real.sqrt (A+B*x^2)) (B*t / Real.sqrt (A+B*t^2)) t := by
    have d₂ : HasDerivAt (fun x : ℝ => A+B*x^2) (B*(2*t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul B).const_add A
    apply ((Real.hasDerivAt_sqrt pos.ne').comp t d₂).congr_deriv
    ring
  have z₁ := (Real.sqrt_pos.mpr p).ne'
  have z₂ := (Real.sqrt_pos.mpr q).ne'
  have der := (rt a b p).div (rt d e q) z₂
  simp only [div_eq_mul_inv] at der
  apply der.congr_deriv
  apply mul_eq_zero_of_left
  apply sub_eq_zero.mpr
  have cancel (A D : ℝ) (nzA:A≠0) (nzD:D≠0) (cross : b*t*D^2=e*t*A^2) :
      b*t*A⁻¹*D = A*(e*t*D⁻¹) := by
    field_simp [nzA,nzD]
    linear_combination cross
  apply cancel _ _ z₁ z₂
  rw [Real.sq_sqrt p.le,Real.sq_sqrt q.le]
  linear_combination t*h

end

end OSR.Toolkit
