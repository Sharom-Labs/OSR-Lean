module

public import OSR.Toolkit.AffineSineEndpointAppell

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open Finset OSR.FractionalPower Filter Topology

/-- A moment of the Appell ray, including the zero displacement. -/
theorem hasDerivAt_appell_moment {b₁ b₂ k₁ k₂ w : ℝ} (j : ℕ)
    (h₁ : k₁*w < 1) (h₂ : k₂*w < 1) :
    HasDerivAt (fun v : ℝ => v^(j+1) / (j+1) * realAppellF1 (j+1) b₁ b₂ (k₁*v) (k₂*v))
      (w^j * ((1-k₁*w)^(-b₁) * (1-k₂*w)^(-b₂))) w := by
  have hj : (0:ℝ) < (j:ℝ)+1 := by positivity
  have ha : ¬ IsNonpositiveInteger ((j:ℝ)+1) := by
    rintro ⟨n,hn⟩; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨z,hz,he⟩ := realAppellF1_deriv (b₁ := b₁) (b₂ := b₂) ha (.inl h₁) (.inl h₂)
  refine (((hasDerivAt_pow (j+1) w).div_const ((j:ℝ)+1)).fun_mul hz).congr_deriv ?_
  rw [pow_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  generalize realAppellF1 (j+1) b₁ b₂ (k₁*w) (k₂*w) = F at he ⊢
  generalize (1-k₁*w)^(-b₁) * (1-k₂*w)^(-b₂) = P at he ⊢
  field_simp [hj.ne']
  linear_combination w^j * he

-- Expanding around `r` leaves a polynomial times two binomial powers.
def affineSinePoleSum (n k : ℕ) (L u : ℝ) : ℝ :=
  let r := 1+|L|
  let w := u-r
  let P := 2*r-1
  let Q := r-L
  let N := 2*n+k+1
  (P^((-(n+1:ℕ):ℤ):ℝ) * Q^((-(k+1:ℕ):ℤ):ℝ)) *
    ∑ j ∈ range (N+1), (N.choose j : ℝ) * r^(N-j) *
      (w^(j+1)/(j+1) * realAppellF1 (j+1) (n+1) (k+1) (-(2/P)*w) (-(1/Q)*w))

theorem hasDerivAt_affine_sine_pole_sum {n k : ℕ} {L u : ℝ} (h₁ : 1/2 < u) (h₂ : L < u) :
    HasDerivAt (affineSinePoleSum n k L)
      (u^(2*n+k+1) * ((2*u-1)^((-(n+1:ℕ):ℤ):ℝ) * (u-L)^((-(k+1:ℕ):ℤ):ℝ))) u := by
  let r := 1+|L|
  let w := u-r
  let P := 2*r-1
  let Q := r-L
  let N := 2*n+k+1
  have hP : 0 < P := by dsimp [P,r]; linarith [abs_nonneg L]
  have hQ : 0 < Q := by dsimp [Q,r]; linarith [le_abs_self L]
  have hP' : 1 - -(2/P)*w = (2*u-1)/P := by dsimp only [w]; field_simp [hP.ne']; dsimp [P]; ring
  have hQ' : 1 - -(1/Q)*w = (u-L)/Q := by dsimp only [w]; field_simp [hQ.ne']; dsimp [Q]; ring
  have h₁' : -(2/P)*w < 1 := by linarith [div_pos (show 0 < 2*u-1 by linarith) hP]
  have h₂' : -(1/Q)*w < 1 := by linarith [div_pos (sub_pos.mpr h₂) hQ]
  have H (j : ℕ) := ((hasDerivAt_appell_moment (b₁ := (n:ℝ)+1) (b₂ := (k:ℝ)+1) j h₁' h₂').comp u ((hasDerivAt_id u).sub_const r)).const_mul
    ((N.choose j : ℝ)*r^(N-j))
  simp only [Function.comp_def, id_eq, mul_one] at H
  have HD := HasDerivAt.fun_sum (u := range (N+1)) (fun j _ => H j)
  refine (HD.const_mul (P^((-(n+1:ℕ):ℤ):ℝ)*Q^((-(k+1:ℕ):ℤ):ℝ))).congr_deriv ?_
  simp only [← mul_assoc _ (w^_) (_ * _), ← sum_mul, hP', hQ']
  have hS : ∑ j ∈ range (N+1), (N.choose j : ℝ)*r^(N-j)*w^j = u^N := by
    conv_rhs => rw [show u = w+r by dsimp only [w]; ring, add_pow]
    exact sum_congr rfl fun j _ => by ring
  rw [hS]
  have e₁ : -((n:ℝ)+1) = ((-(n+1:ℕ):ℤ):ℝ) := by push_cast; rfl
  have e₂ : -((k:ℝ)+1) = ((-(k+1:ℕ):ℤ):ℝ) := by push_cast; rfl
  rw [e₁,e₂]
  simp only [Real.rpow_intCast, div_zpow]
  have hPn := zpow_ne_zero (-(n+1:ℕ):ℤ) hP.ne'
  have hQk := zpow_ne_zero (-(k+1:ℕ):ℤ) hQ.ne'
  field_simp; exact mul_comm _ _

/-- The odd negative cosine powers: send the selected sine endpoint to infinity. -/
theorem hasDerivAt_affine_sine_odd_negative {a b e f g t : ℝ} {n k : ℕ}
    (hf : f ≠ 0) (hb : b ≠ 0) (hc : Real.cos (e+f*t) ≠ 0) (hX : a+b*Real.sin (e+f*t) ≠ 0) :
    let p : ℤ := -((2*n+1:ℕ):ℤ)
    let m : ℤ := -((k+1:ℕ):ℤ)
    let s := fun v => Real.sin (e+f*v)
    let c := fun v => Real.cos (e+f*v)
    let d := fun v => quotientSign (b*(a+b*s v))
    let A := fun v => a+d v*b
    let U := fun v => (1-d v*s v)⁻¹
    HasDerivAt (fun v => d v * g^(p:ℝ) * (A v)^(m:ℝ) / f * affineSinePoleSum n k (d v*b/A v) (U v))
      ((g*c t)^(p:ℝ) * (a+b*s t)^(m:ℝ)) t := by
  dsimp only
  let p : ℤ := -((2*n+1:ℕ):ℤ)
  let m : ℤ := -((k+1:ℕ):ℤ)
  let q : ℤ := -((n+1:ℕ):ℤ)
  let s := fun v => Real.sin (e+f*v)
  let c := fun v => Real.cos (e+f*v)
  let d := quotientSign (b*(a+b*s t))
  let A := a+d*b
  let L := d*b/A
  let w := fun v => 1-d*s v
  let U := fun v => (w v)⁻¹
  change c t ≠ 0 at hc
  change a+b*s t ≠ 0 at hX
  have hphase : HasDerivAt (fun v : ℝ => e+f*v) f t := by
    convert ((hasDerivAt_id t).const_mul f).const_add e using 1 <;> simp [add_comm]
  have ds : HasDerivAt s (c t*f) t := (Real.hasDerivAt_sin _).comp t hphase
  have htrig : s t ^ 2+c t ^ 2=1 := Real.sin_sq_add_cos_sq _
  have hs' : |s t| < 1 := by
    nlinarith [sq_pos_of_ne_zero hc, sq_abs (s t), abs_nonneg (s t)]
  obtain ⟨hw,hw',hA⟩ := affine_sine_endpoint_ratio hb hX hs'
  change 0 < w t at hw
  change 0 < 1+d*s t at hw'
  change 0 < (a+b*s t)/A at hA
  have hA₀ : A ≠ 0 := by intro h; simp [h] at hA
  have hd := quotientSign_sq (mul_ne_zero hb hX)
  change d^2=1 at hd
  have hSq : c t^2 = (2*U t-1)/(U t)^2 := by
    have he : c t^2 = 2*w t - w t^2 := by dsimp only [w]; linear_combination (s t)^2 * hd + htrig
    rw [he]; dsimp only [U]; field_simp [hw.ne']
  have hAX : a+b*s t = A * (U t-L)/U t := by
    dsimp only [U,L]; field_simp [hw.ne',hA₀]; dsimp only [A,w]
    linear_combination -b*s t*hd
  have hU : 0 < U t := inv_pos.mpr hw
  have hu₁ : 1/2 < U t := by
    change (1:ℝ)/2 < (w t)⁻¹
    rw [← one_div]
    apply (lt_div_iff₀ hw).2
    dsimp only [w]; linarith
  have hu₂ : L < U t := by
    have he : (a+b*s t)/A = (U t-L)/U t := by rw [hAX, mul_div_assoc, mul_div_cancel_left₀ _ hA₀]
    rw [he] at hA
    exact sub_pos.mp (by simpa [hU.ne'] using (mul_pos hA hU))
  have dw : HasDerivAt w (-(d*(c t*f))) t := (ds.const_mul d).const_sub 1
  have du : HasDerivAt U (d*f*c t*U t^2) t := by
    refine (dw.inv hw.ne').congr_deriv ?_
    dsimp only [U]; rw [inv_pow]; ring
  have hD := ((hasDerivAt_affine_sine_pole_sum (n := n) (k := k) hu₁ hu₂).comp t du).const_mul
    (d * g^(p:ℝ) * A^(m:ℝ) / f)
  refine (hD.congr_deriv ?_).congr_of_eventuallyEq ?_
  · change _ = (g*c t)^(p:ℝ) * (a+b*s t)^(m:ℝ)
    simp only [Real.rpow_intCast]
    have hp : p = q*2+1 := by dsimp [p,q]; ring
    have hNat : (((2*n+k+1:ℕ):ℤ)) = -(2*q+m)-2 := by dsimp [q,m]; ring
    have hCos : c t^p = ((2*U t-1)^q / ((U t)^2)^q) * c t := by
      rw [hp, zpow_add₀ hc, zpow_one, mul_comm q, zpow_mul, zpow_ofNat, hSq, div_zpow]
    rw [mul_zpow, hCos, hAX, div_zpow, mul_zpow, ← zpow_natCast, ← zpow_ofNat (U t) 2, ← zpow_mul]
    have key : (U t)^((2*n+k+1:ℕ):ℤ)*(U t)^(2:ℤ)*(U t)^(2*q)*(U t)^m = 1 := by
      rw [← zpow_add₀ hU.ne', ← zpow_add₀ hU.ne', ← zpow_add₀ hU.ne', hNat]
      rw [show -(2*q+m)-2+2+2*q+m = 0 by ring, zpow_zero]
    have hUq := zpow_ne_zero (2*q) hU.ne'
    have hUm := zpow_ne_zero m hU.ne'
    field_simp [hf]
    calc
      _ = (d^2 * ((U t)^((2*n+k+1:ℕ):ℤ)*(U t)^(2:ℤ)*(U t)^(2*q)*(U t)^m)) *
        (g^p*(2*U t-1)^q*(U t-L)^m) := by ring
      _ = _ := by rw [hd,key]; ring
  · filter_upwards [quotientSign_eventually_eq (u := fun v => b*(a+b*s v)) (t := t) (by fun_prop)
        (mul_ne_zero hb hX)] with v hv
    rw [hv]
    rfl

end OSR.Toolkit
