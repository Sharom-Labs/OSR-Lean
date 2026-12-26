module

public import OSR.Toolkit.AppellF1
public import OSR.Toolkit.RealCosecantEllipticCharts
import OSR.Toolkit.WeightedCosecantAppell

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR.Heads Filter Topology

private theorem cosecant_appell_parameters {m : ℝ} (hm : ∀ k : ℤ, m ≠ k) (i : ℤ) :
    ¬IsNonpositiveInteger (m+i) := by
  intro ⟨n,hn⟩
  apply hm (-(n:ℤ)-i)
  push_cast
  linarith

/-- The two real Appell charts for a half-wave of the weighted cosecant power. -/
theorem hasDerivAt_cosecant_appell_dual {A B C D m u : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hV : 0 < A+B*u^2) (hm : ∀ k : ℤ, m ≠ k) :
    let p := ellipticChartPositive A
    let n := 1-p
    let L := -A/B
    let z := fun v => p*v^2 + n*(v^2-L)
    let r := p*(-B/A)+n*(-1/L)
    let s := -1/(2+n*L)
    let a := p/2+n*(m+1)
    let b := -(p*m)+n/2
    let F := fun a v => realAppellF1 a b (2⁻¹) (r*z v) (s*z v)
    let J := fun v => (p*v+n*v/(p+|v|))*(p+n*z v)^(n*(m+1))*
      (((C+D*n*L)/a)*F a v + ((D*z v)/(a+1))*F (a+1) v)
    (0 < p+n*L ∧ 0 < 2+n*L ∧ 0 < p+|u| ∧ 0 < p+n*z u ∧ 0 < p*A+n*B ∧
      ¬IsNonpositiveInteger a ∧ ¬IsNonpositiveInteger (a+1) ∧ r*z u < 1 ∧ s*z u < 1) ∧
    HasDerivAt (fun v => ((p*A+n*B)^m/(√(p+n*L)*√(2+n*L)))*J v)
      (2*((C+D*u^2)*(A+B*u^2)^m/√(2+u^2))) u := by
  dsimp only
  let L := -A/B
  have hL0 : L ≠ 0 := div_ne_zero (neg_ne_zero.mpr hA) hB
  rcases lt_or_gt_of_ne hA with hn|hp
  · have hP : ellipticChartPositive A = 0 := by
      rw [ellipticChartPositive,abs_of_neg hn,div_neg,div_self hA]; norm_num
    have hBp : 0 < B := by
      by_contra! h; linarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg u)]
    have hL : 0 < L := div_pos (neg_pos.mpr hn) hBp
    let z := fun v : ℝ => v^2-L
    let r := -1/L
    let s := -1/(2+L)
    have hz : 0 < z u := sub_pos.mpr ((div_lt_iff₀ hBp).2 (by linarith))
    have hu : u ≠ 0 := by rintro rfl; simp at hV; linarith
    have hr : r*z u < 1 := (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hL) hz).trans zero_lt_one
    have hs : s*z u < 1 := (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (by positivity : 0 < 2+L)) hz).trans zero_lt_one
    have ha := cosecant_appell_parameters hm 1
    have ha' := cosecant_appell_parameters hm 2
    push_cast at ha ha'
    simp only [hP,zero_mul,sub_zero,one_mul,zero_add,zero_div,add_zero,neg_zero]
    refine ⟨⟨hL,by positivity,abs_pos.mpr hu,hz,hBp,ha,by convert ha' using 1; ring_nf,hr,hs⟩,?_⟩
    have hd1 := hasDerivAt_appellF1_linear (k := r) (l := s) (b := (2:ℝ)⁻¹) (c := (2:ℝ)⁻¹) hz ha hr hs
    have hd2 := hasDerivAt_appellF1_linear (k := r) (l := s) (b := (2:ℝ)⁻¹) (c := (2:ℝ)⁻¹) hz ha' hr hs
    have dz : HasDerivAt z (2*u) u := by simpa [z] using ((hasDerivAt_id' u).fun_pow 2).sub_const L
    have hsign : ∀ᶠ v : ℝ in 𝓝 u, v/|v| = u/|u| := by
      rcases lt_or_gt_of_ne hu with h|h
      · filter_upwards [continuousAt_id.eventually_lt_const h] with v hv
        change v < 0 at hv
        rw [abs_of_neg hv,abs_of_neg h,div_neg,div_self hv.ne,div_neg,div_self h.ne]
      · filter_upwards [continuousAt_id.eventually_const_lt h] with v hv
        change 0 < v at hv
        rw [abs_of_pos hv,abs_of_pos h,div_self hv.ne',div_self h.ne']
    have dd := ((((hd1.const_mul (C+D*L)).add (hd2.const_mul D)).comp u dz).const_mul
      ((B^m/(√L*√(2+L)))*(u/|u|)))
    refine (dd.congr_deriv ?_).congr_of_eventuallyEq ?_
    · change B^m/(√L*√(2+L))*(u/|u|)*(((C+D*L)*((z u)^(m+1-1)*_) +
        D*((z u)^(m+2-1)*_))*(2*u)) = _
      rw [add_sub_cancel_right,show m+2-1=m+1 by ring,Real.rpow_add_one hz.ne']
      have eR : 1-r*z u = u^2/L := by dsimp [r,z]; field_simp; ring
      have eS : 1-s*z u = (2+u^2)/(2+L) := by dsimp [s,z]; field_simp; ring
      have eV : A+B*u^2 = B*z u := by dsimp [z,L]; field_simp; ring
      have hs0 : 0 < 2+L := by positivity
      have ht0 : 0 < 2+u^2 := by positivity
      have eR' : (1-r*z u)^(-(2:ℝ)⁻¹) = √L/|u| := by
        rw [eR, Real.rpow_neg (by positivity), ← one_div, show (2:ℝ)⁻¹ = 1/2 by norm_num, ← Real.sqrt_eq_rpow,
          Real.sqrt_div (sq_nonneg u),Real.sqrt_sq_eq_abs,one_div_div]
      have eS' : (1-s*z u)^(-(2:ℝ)⁻¹) = √(2+L)/√(2+u^2) := by
        rw [eS,Real.rpow_neg (by positivity), ← one_div, show (2:ℝ)⁻¹ = 1/2 by norm_num, ← Real.sqrt_eq_rpow,
          Real.sqrt_div ht0.le,one_div_div]
      rw [eV,Real.mul_rpow hBp.le hz.le,eR',eS']
      field_simp [(Real.sqrt_pos.2 hL).ne',(Real.sqrt_pos.2 hs0).ne',(Real.sqrt_pos.2 ht0).ne',abs_ne_zero.mpr hu]
      rw [sq_abs]
      dsimp only [z]; ring
    · have hzNear : ∀ᶠ v in 𝓝 u, 0 < z v := dz.continuousAt.eventually_const_lt hz
      filter_upwards [hsign,hzNear] with v hv hvz
      simp only [mul_one,one_div]
      change B^m/(√L*√(2+L))*(v/|v| * (z v)^(m+1)*
        ((C+D*L)/(m+1)*realAppellF1 (m+1) (2⁻¹) (2⁻¹) (r*z v) (s*z v) +
          D*z v/(m+1+1)*realAppellF1 (m+1+1) (2⁻¹) (2⁻¹) (r*z v) (s*z v))) = _
      simp only [hv,Function.comp_apply,Pi.add_apply,show m+1+1 = m+2 by ring,
        show (z v)^(m+2) = (z v)^(m+1)*z v by
          rw [show m+2=m+1+1 by ring,Real.rpow_add_one hvz.ne']]
      ring
  · have hP : ellipticChartPositive A = 1 := by
      rw [ellipticChartPositive,abs_of_pos hp,div_self hA]; norm_num
    let r := -B/A
    have eR : 1-r*u^2 = (A+B*u^2)/A := by dsimp [r]; field_simp; ring
    have hr : r*u^2 < 1 := sub_pos.mp (eR ▸ div_pos hV hp)
    have hs : (-1/2 : ℝ)*u^2 < 1 := (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg u)).trans_lt zero_lt_one
    simp only [hP,sub_self,one_mul,zero_mul,add_zero,zero_add,zero_div,sub_zero,Real.rpow_zero,mul_one,
      Real.sqrt_one,one_div]
    refine ⟨⟨one_pos,by norm_num,by positivity,one_pos,hp,?_,?_,hr,hs⟩,?_⟩
    · rintro ⟨n,hn⟩
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    · rintro ⟨n,hn⟩
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    have d1 := hasDerivAt_appellF1_quadratic (k := r) (b := -m) (c := (2:ℝ)⁻¹) (n := 1) (by norm_num) hr hs
    have d2 := hasDerivAt_appellF1_quadratic (k := r) (b := -m) (c := (2:ℝ)⁻¹) (n := 3) (by norm_num) hr hs
    norm_num [show (3:ℝ)/2=2⁻¹+1 by norm_num] at d1 d2
    refine ((((d1.const_mul (2*C)).add (d2.const_mul (2*D))).const_mul (A^m/√2)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · change A^m/√2*(2*C*((1-r*u^2)^m*(1+1/2*u^2)^(-(1/2:ℝ)))+
        2*D*(u^2*((1-r*u^2)^m*(1+1/2*u^2)^(-(1/2:ℝ))))) = _
      have eS : 1+1/2*u^2 = (2+u^2)/2 := by ring
      rw [eR,eS,Real.div_rpow hV.le hp.le,Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,Real.sqrt_div (by positivity)]
      field_simp [(Real.rpow_pos_of_pos hp m).ne',(Real.sqrt_pos.2 (by positivity : 0 < 2+u^2)).ne']
    · exact .of_forall fun v => by
        change A^m/√2*(v*_) = A^m/√2*_
        simp only [Pi.add_apply, r, show (2:ℝ)⁻¹ = 1/2 by norm_num,
          show (1:ℝ)/2+1=3/2 by norm_num,show -(1/2*v^2)=(-1/2)*v^2 by ring]
        ring_nf

end OSR.Toolkit
