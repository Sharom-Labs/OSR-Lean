module

public import Mathlib.Analysis.Complex.Basic
public import OSR.RubiExtension.Toolkit.RationalGerm
import OSR.RubiExtension.Toolkit.SquareNormalization

@[expose] public section

/-! # Secant translation on a monic complex cubic -/
namespace OSR.RubiExtension.Toolkit

open Filter Topology

abbrev monicCubic (A B C t : ℂ) : ℂ := t^3+A*t^2+B*t+C

abbrev monicCubicSlope (A B t : ℂ) : ℂ := 3*t^2+2*A*t+B

noncomputable abbrev cubicSecantX (A b d t y : ℂ) : ℂ := ((y-d)/(t-b))^2-A-t-b

noncomputable abbrev cubicSecantY (A b d t y : ℂ) : ℂ := -y+((y-d)/(t-b))*(t-cubicSecantX A b d t y)

private theorem monic_cubic_secant_factor {A B C b d t y : ℂ} (ht : t ≠ b)
    (hb : d^2 = monicCubic A B C b) (hy : y^2 = monicCubic A B C t) :
    ∀ v, monicCubic A B C v - (y+((y-d)/(t-b))*(v-t))^2 =
      (v-b)*(v-t)*(v-cubicSecantX A b d t y) := by
  let s := (y-d)/(t-b)
  have hs : s*(t-b) = y-d := div_mul_cancel₀ _ (sub_ne_zero.mpr ht)
  have hcoeff : B + 2*(s^2)*t-2*s*y = (t+b)*(-A+s^2-t-b) + t*b := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ht)
    change _ * (t-b) = _ * (t-b)
    -- The line has the prescribed values at the two points.
    have hdiff : y^2-d^2 = (t-b)*(t^2+t*b+b^2+A*(t+b)+B) := by
      rw [hy,hb]
      ring
    have hprod : s^2*(t-b)^2 = (y-d)^2 := by rw [← mul_pow,hs]
    linear_combination -hdiff + hprod - 2*y*hs
  intro v
  change monicCubic A B C v - (y+s*(v-t))^2 = (v-b)*(v-t)*(v-(s^2-A-t-b))
  change y^2 = t^3+A*t^2+B*t+C at hy
  linear_combination -hy + (v-t)*hcoeff

/-- The translated point lies on the same cubic. Reflection of the line
in the horizontal axis gives the inverse secant whenever it is defined. -/
theorem monic_cubic_secant {A B C b d t y : ℂ} (ht : t ≠ b)
    (hb : d^2 = monicCubic A B C b) (hy : y^2 = monicCubic A B C t) :
    let v := cubicSecantX A b d t y
    let z := cubicSecantY A b d t y
    z^2 = monicCubic A B C v ∧
      (v ≠ b → cubicSecantX A b (-d) v z = t ∧ cubicSecantY A b (-d) v z = y) := by
  intro v z
  let s := (y-d)/(t-b)
  have hs : s*(t-b) = y-d := div_mul_cancel₀ _ (sub_ne_zero.mpr ht)
  have hz : z = -(y+s*(v-t)) := by dsimp [z,s,v]; ring
  refine ⟨?_,fun hv => ?_⟩
  · have hf := monic_cubic_secant_factor ht hb hy v
    rw [sub_self,mul_zero,sub_eq_zero] at hf
    rw [hz,neg_sq]
    exact hf.symm
  · have hu : (z-(-d))/(v-b) = -s := by
      apply (div_eq_iff (sub_ne_zero.mpr hv)).mpr
      rw [hz]
      linear_combination hs
    constructor
    · change ((z-(-d))/(v-b))^2-A-v-b = t
      rw [hu]
      dsimp [v,s]
      ring
    · change -z+((z-(-d))/(v-b))*(v-(((z-(-d))/(v-b))^2-A-v-b)) = y
      rw [hu,hz]
      dsimp [v,s]
      ring

/-- Derivatives of the translated coordinates, without dividing by the
second coordinate of the image. In particular, this holds at a branch. -/
theorem monic_cubic_secant_deriv {A B C b d t : ℂ} {Y : ℂ → ℂ}
    (ht : t ≠ b) (hy₀ : Y t ≠ 0) (hb : d^2 = monicCubic A B C b)
    (hy : Y t^2 = monicCubic A B C t)
    (hY : HasDerivAt Y (monicCubicSlope A B t/(2*Y t)) t) :
    let V (u : ℂ) := cubicSecantX A b d u (Y u)
    let Z (u : ℂ) := cubicSecantY A b d u (Y u)
    HasDerivAt V (Z t/Y t) t ∧ HasDerivAt Z (monicCubicSlope A B (V t)/(2*Y t)) t := by
  intro V Z
  let y := Y t
  let s (u : ℂ) := (Y u-d)/(u-b)
  let v := V t
  let z := Z t
  have hst : s t*(t-b) = y-d := div_mul_cancel₀ _ (sub_ne_zero.mpr ht)
  have hfactor := monic_cubic_secant_factor ht hb hy
  have hline (u : ℂ) : HasDerivAt (fun w => monicCubic A B C w-(y+s t*(w-t))^2)
      (monicCubicSlope A B u-2*s t*(y+s t*(u-t))) u := by
    have hid := hasDerivAt_id u
    have h0 := (((hid.fun_pow 3).add ((hid.fun_pow 2).const_mul A)).add (hid.const_mul B)).add_const C
    have h1 := (((hid.sub_const t).const_mul (s t)).const_add y).fun_pow 2
    refine (h0.sub h1).congr_deriv ?_
    simp only [id_eq]
    ring
  have hL (u : ℂ) : HasDerivAt (fun w => (w-b)*(w-t)*(w-v))
      ((u-t)*(u-v)+(u-b)*(u-v)+(u-b)*(u-t)) u := by
    have hid := hasDerivAt_id u
    refine (((hid.sub_const b).fun_mul (hid.sub_const t)).fun_mul (hid.sub_const v)).congr_deriv ?_
    simp only [id_eq]
    ring
  have hCoeff (u : ℂ) : monicCubicSlope A B u-2*s t*(y+s t*(u-t)) =
      (u-t)*(u-v)+(u-b)*(u-v)+(u-b)*(u-t) :=
    ((hline u).congr_of_eventuallyEq (.of_forall fun w => (hfactor w).symm)).unique (hL u)
  have hCt : monicCubicSlope A B t-2*s t*y = (t-b)*(t-v) := by simpa using hCoeff t
  have hz : z = s t*(t-v)-y := by dsimp [z,Z,s,y,v,V]; ring
  have hCv : monicCubicSlope A B v+2*s t*z = (v-b)*(v-t) := by
    have h := hCoeff v
    rw [hz]
    linear_combination h
  have hsd : HasDerivAt s ((t-v)/(2*y)) t := by
    refine ((hY.sub_const d).div ((hasDerivAt_id t).sub_const b) (sub_ne_zero.mpr ht)).congr_deriv ?_
    change ((monicCubicSlope A B t/(2*y))*(t-b)-(y-d)*1)/(t-b)^2 = _
    have hy' : 2*y ≠ 0 := mul_ne_zero two_ne_zero hy₀
    have hh : monicCubicSlope A B t/(2*y)-s t = (t-b)*(t-v)/(2*y) := by
      rw [div_sub' hy']
      congr 1
      linear_combination hCt
    rw [← hst]
    calc
      _ = ((monicCubicSlope A B t/(2*y)-s t)*(t-b))/(t-b)^2 := by ring
      _ = _ := by rw [hh]; field_simp [sub_ne_zero.mpr ht]
  have hvd : HasDerivAt V (z/y) t := by
    refine (((hsd.fun_pow 2).sub_const A).sub (hasDerivAt_id t) |>.sub_const b).congr_deriv ?_
    change 2*s t^1*((t-v)/(2*y))-1 = _
    rw [hz]
    field_simp [show y ≠ 0 from hy₀]
  refine ⟨hvd,?_⟩
  refine ((hY.neg).add (hsd.fun_mul ((hasDerivAt_id t).sub hvd))).congr_deriv ?_
  simp only [Pi.sub_apply,id_eq]
  change -(monicCubicSlope A B t/(2*y))+(((t-v)/(2*y))*(t-v)+s t*(1-z/y)) = _
  calc
    _ = (-(monicCubicSlope A B t)+(t-v)^2+2*s t*(y-z))/(2*y) := by
      field_simp [show y ≠ 0 from hy₀]
      ring
    _ = _ := by
      congr 1
      linear_combination -hCt-hCv

private theorem monic_cubic_center_candidate {A B C r s h t y : ℂ} (hA : A = -(r+s+h))
    (hP : ∀ u, monicCubic A B C u = (u-r)*(u-s)*(u-h))
    (hr : t ≠ r) (hrs : r ≠ s) (hrh : r ≠ h) (hy : y^2 = monicCubic A B C t) :
    let b := r+(r-s)*(r-h)/(t-r)
    let d := y/(t-r)*(b-r)
    b ≠ r ∧ d^2 = monicCubic A B C b ∧
      (t ≠ b → cubicSecantX A b d t y = r ∧ cubicSecantY A b d t y = 0) := by
  intro b d
  have hn := sub_ne_zero.mpr hr
  have hbr : b ≠ r := by
    change r+(r-s)*(r-h)/(t-r) ≠ r
    simpa using div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hrs) (sub_ne_zero.mpr hrh)) hn
  let l := y/(t-r)
  have hl : l*(t-r) = y := div_mul_cancel₀ _ hn
  have hb : l^2-A-t-r = b := by
    have ht : y^2 = (t-r)*(t-s)*(t-h) := hy.trans (hP t)
    have hl₂ : l^2 = (t-s)*(t-h)/(t-r) := by
      dsimp [l]
      rw [div_pow,ht,pow_two]
      field_simp [hn]
    rw [hl₂,hA]
    dsimp [b]
    field_simp [hn]
    ring
  have hc := monic_cubic_secant (A := A) (B := B) (C := C) (d := 0) (y := -y) hr
    (by simp [hP]) (by simpa only [neg_sq] using hy)
  have hx : cubicSecantX A r 0 t (-y) = b := by
    change ((-y-0)/(t-r))^2-A-t-r = b
    simpa only [sub_zero,neg_div,neg_sq] using hb
  have hd : cubicSecantY A r 0 t (-y) = d := by
    change -(-y)+((-y-0)/(t-r))*(t-cubicSecantX A r 0 t (-y)) = l*(b-r)
    rw [hx,sub_zero,neg_div]
    change -(-y)+(-l)*(t-b) = l*(b-r)
    linear_combination -hl
  have hDb : d^2 = monicCubic A B C b := by simpa only [hx,hd] using hc.1
  refine ⟨hbr,hDb,fun ht => ?_⟩
  have hs : (y-d)/(t-b) = l := by
    apply (div_eq_iff (sub_ne_zero.mpr ht)).mpr
    change y-l*(b-r) = l*(t-b)
    linear_combination -hl
  have hv : cubicSecantX A b d t y = r := by
    change ((y-d)/(t-b))^2-A-t-b = r
    rw [hs]
    linear_combination hb
  refine ⟨hv,?_⟩
  change -y+((y-d)/(t-b))*(t-cubicSecantX A b d t y) = 0
  rw [hs,hv,hl,neg_add_cancel]

/-- Every nonbranch evaluation point can be sent exactly to a finite
branch by one genuine secant with a genuine inverse. Of two candidate
branches at most one has a translation whose secant denominator is zero
at the source. No new affine chart at a regular nonzero amplitude is
required. -/
theorem monic_cubic_center_exists {r s h t y : ℂ}
    (hrs : r ≠ s) (hrh : r ≠ h) (hsh : s ≠ h)
    (hy : y^2 = (t-r)*(t-s)*(t-h)) (hy₀ : y ≠ 0) :
    let A := -(r+s+h)
    let B := r*s+r*h+s*h
    let C := -r*s*h
    ∃ b d o p q : ℂ, o ≠ p ∧ o ≠ q ∧ p ≠ q ∧
      (∀ u, monicCubic A B C u = (u-o)*(u-p)*(u-q)) ∧
      t ≠ b ∧ o ≠ b ∧ d^2 = monicCubic A B C b ∧
      cubicSecantX A b d t y = o ∧ cubicSecantY A b d t y = 0 := by
  intro A B C
  have hP (u : ℂ) : monicCubic A B C u = (u-r)*(u-s)*(u-h) := by dsimp [A,B,C]; ring
  have hr : t ≠ r := by rintro rfl; exact (pow_ne_zero 2 hy₀) (by simpa using hy)
  have hs : t ≠ s := by rintro rfl; exact (pow_ne_zero 2 hy₀) (by simpa using hy)
  have hh : t ≠ h := by rintro rfl; exact (pow_ne_zero 2 hy₀) (by simpa using hy)
  have hy' := hy.trans (hP t).symm
  let br := r+(r-s)*(r-h)/(t-r)
  let bs := s+(s-r)*(s-h)/(t-s)
  by_cases hbr : t ≠ br
  · obtain ⟨hne,hD,hsec⟩ := monic_cubic_center_candidate (B := B) (C := C) (A := A) rfl hP hr hrs hrh hy'
    exact ⟨br,y/(t-r)*(br-r),r,s,h,hrs,hrh,hsh,hP,hbr,hne.symm,hD,(hsec hbr).1,(hsec hbr).2⟩
  · have hbs : t ≠ bs := by
      intro ht
      have e₁ : (t-r)^2 = (r-s)*(r-h) := by
        have he : t-r = (r-s)*(r-h)/(t-r) := sub_eq_of_eq_add (by simpa [br,add_comm] using not_ne_iff.mp hbr)
        linear_combination -(div_eq_iff (sub_ne_zero.mpr hr)).mp he.symm
      have e₂ : (t-s)^2 = (s-r)*(s-h) := by
        have he : t-s = (s-r)*(s-h)/(t-s) := sub_eq_of_eq_add (by simpa [bs,add_comm] using ht)
        linear_combination -(div_eq_iff (sub_ne_zero.mpr hs)).mp he.symm
      have he : (t-h)*(r-s)*2 = 0 := by linear_combination e₂-e₁
      exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hh) (sub_ne_zero.mpr hrs)) two_ne_zero) he
    have hP' (u : ℂ) : monicCubic A B C u = (u-s)*(u-r)*(u-h) := by rw [hP,mul_comm (u-r)]
    have hA : A = -(s+r+h) := by dsimp [A]; ring
    obtain ⟨hne,hD,hsec⟩ := monic_cubic_center_candidate hA hP' hs hrs.symm hsh hy'
    exact ⟨bs,y/(t-s)*(bs-s),s,r,h,hrs.symm,hsh,hrh,hP',hbs,hne.symm,hD,(hsec hbs).1,(hsec hbs).2⟩

end OSR.RubiExtension.Toolkit
