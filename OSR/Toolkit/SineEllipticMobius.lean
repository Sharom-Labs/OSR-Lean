module

public import OSR.Toolkit.EllipticArc
public import OSR.Toolkit.SlitRoots

@[expose] public section

/-! # Principal radical ratios for the sine elliptic coordinate -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- For real slope `b`, the ratio of principal roots of `r+bz` and `z` is the principal
root of the ratio when either `b ≥ 0` or the intercept `r` is positive. -/
theorem complex_sqrt_affine_mul_inv {r b : ℝ} {z : ℂ} (hs : 0 ≤ b ∨ 0 < r)
    (hz : z ∈ Complex.slitPlane) (hu : (r + b * z : ℂ) ∈ Complex.slitPlane) :
    (r + b * z) * z⁻¹ ∈ Complex.slitPlane ∧
      ComplexFunctions.sqrt ((r + b * z) * z⁻¹) = ComplexFunctions.sqrt (r + b * z) * (ComplexFunctions.sqrt z)⁻¹ := by
  have sqrt_sq (w : ℂ) : ComplexFunctions.sqrt w ^ 2 = w := by simp [ComplexFunctions.sqrt]

  let u : ℂ := r + b * z
  let p := ComplexFunctions.sqrt u
  let q := ComplexFunctions.sqrt z
  have hp := complex_sqrt_re hu
  have hq := complex_sqrt_re hz
  have hp' : 2 * p.re * p.im = b * z.im := by
    have h := congrArg Complex.im (sqrt_sq u)
    change (p ^ 2).im = u.im at h
    simp [u, pow_two, Complex.mul_im] at h
    linarith
  have hq' : 2 * q.re * q.im = z.im := by
    have h := congrArg Complex.im (sqrt_sq z)
    change (q ^ 2).im = z.im at h
    simp [pow_two, Complex.mul_im] at h
    linarith
  have hq0 : q ≠ 0 := fun h => by have hq : 0 < q.re := hq; simp [h] at hq
  have hN := Complex.normSq_pos.2 hq0
  have key : 0 < p.re * q.re + p.im * q.im := by
    rcases le_or_gt 0 b with hb | hb
    · have hi : 0 ≤ p.im * q.im := by
        have he : (2 * p.re * (2 * q.re)) * (p.im * q.im) = b * z.im ^ 2 := by
          linear_combination 2 * q.re * q.im * hp' + b * z.im * hq'
        exact nonneg_of_mul_nonneg_right (he.symm ▸ mul_nonneg hb (sq_nonneg z.im)) (by positivity)
      exact add_pos_of_pos_of_nonneg (mul_pos hp hq) hi
    · have hr := hs.resolve_left hb.not_ge
      let N := p * (star q)
      have hnum : N.re = p.re * q.re + p.im * q.im := by simp [N, Complex.mul_re]
      have him : N.im = p.im * q.re - p.re * q.im := by simp [N, Complex.mul_im, sub_eq_add_neg]; ring
      have hsq : N ^ 2 = u * star z := by
        dsimp only [N]
        rw [mul_pow, ← star_pow]; dsimp only [p, q]; rw [sqrt_sq, sqrt_sq]
      have hi := congrArg Complex.im hsq
      have he : 2 * N.re * N.im = -r * z.im := by
        simp [pow_two, Complex.mul_im, u, Complex.add_re, Complex.add_im, Complex.mul_re] at hi
        linarith
      rcases lt_trichotomy z.im 0 with hz' | hz' | hz'
      · have hp0 := pos_of_mul_pos_right (hp'.symm ▸ mul_pos_of_neg_of_neg hb hz') (by positivity : 0 ≤ 2 * p.re)
        have hq0' := neg_of_mul_neg_right (hq'.symm ▸ hz') (by positivity : 0 ≤ 2 * q.re)
        have hNi : 0 < N.im := by rw [him]; nlinarith [mul_pos hp0 hq, mul_neg_of_pos_of_neg hp hq0']
        rw [← hnum]
        have hh : 0 < (2 * N.im) * N.re := by
          rw [show (2 * N.im) * N.re = 2 * N.re * N.im by ring, he]
          exact mul_pos_of_neg_of_neg (neg_lt_zero.2 hr) hz'
        exact pos_of_mul_pos_right hh (by positivity)
      · have hq0' : q.im = 0 := by
          have ht : 2 * q.re * q.im = 0 := hq'.trans hz'
          exact (mul_eq_zero.1 ht).resolve_left (by positivity)
        simpa [hq0'] using mul_pos hp hq
      · have hp0 := neg_of_mul_neg_right (hp'.symm ▸ mul_neg_of_neg_of_pos hb hz') (by positivity : 0 ≤ 2 * p.re)
        have hq0' := pos_of_mul_pos_right (hq'.symm ▸ hz') (by positivity : 0 ≤ 2 * q.re)
        have hNi : N.im < 0 := by rw [him]; nlinarith [mul_neg_of_neg_of_pos hp0 hq, mul_pos hp hq0']
        rw [← hnum]
        have hh : 0 < (-2 * N.im) * N.re := by
          rw [show (-2 * N.im) * N.re = -(2 * N.re * N.im) by ring, he]
          exact neg_pos.2 (mul_neg_of_neg_of_pos (neg_lt_zero.2 hr) hz')
        exact pos_of_mul_pos_right hh (by linarith)
  refine mem_slitPlane_and_sqrt_eq_of_sq_eq (w := p * q⁻¹) ?_ ?_
  · rw [Complex.mul_re, Complex.inv_re, Complex.inv_im]
    convert div_pos key hN using 1; ring
  · dsimp only [p, q, u]
    rw [mul_pow, inv_pow, sqrt_sq, sqrt_sq]

/-- Positive real square forces a complex number to be real. -/
theorem im_eq_zero_of_positive_square {z : ℂ} (hi : (z ^ 2).im = 0) (hr : 0 < (z ^ 2).re) : z.im = 0 := by
  rw [pow_two, Complex.mul_im] at hi
  rw [pow_two, Complex.mul_re] at hr
  by_contra hn
  have h : z.re = 0 := by
    have hh : (2 * z.re) * z.im = 0 := by linear_combination hi
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hh).resolve_right hn)).resolve_left two_ne_zero
  simp [h] at hr
  nlinarith [sq_nonneg z.im]

/-- The two principal root ratios at the elliptic coordinate `cos u / (1 + d sin u)`.
The affine base can be constant on any slit ray. Otherwise its coefficients are real
and its printed endpoint is positive. -/
theorem sine_elliptic_mobius_roots (E : HeadInterpretation ℂ) {a b s w : ℂ}
    (h : b = 0 ∨ (b.im = 0 ∧ (a+b).im = 0 ∧ 0 < (a+b).re))
    (hs : s ∈ Complex.slitPlane) (ha : a + b * s ∈ Complex.slitPlane)
    (hw : w ^ 2 = (1 - s) * (1 + s)⁻¹) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let m := (b + -a) * (a + b)⁻¹
    SquareRootDefinedAndNonzero I (a+b) ∧ SquareRootDefinedAndNonzero I (1+s) ∧
      (SquareRootDefinedAndNonzero I (1 - w ^ 2) ∧
        I.root (1 - w ^ 2) 2 = I.root 2 2 * (I.root s 2 * (I.root (1+s) 2)⁻¹)) ∧
      (SquareRootDefinedAndNonzero I (1 - m * w ^ 2) ∧ I.root (1 - m * w ^ 2) 2 =
        I.root 2 2 * (I.root (a+b) 2)⁻¹ * (I.root (a+b*s) 2 * (I.root (1+s) 2)⁻¹)) := by
  intro I m
  let R := EllipticRadicandLaws.complex E
  let T := BranchCutPointLaws.complex E
  let S := PositivityLaws.complex E
  have hss : SquareRootDefinedAndNonzero I s := squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 hs
  have hz : SquareRootDefinedAndNonzero I (1+s) := by rw [add_comm]; exact T.add _ _ R.one_pos hss
  have h0 := hz.2
  obtain ⟨h1, h1v⟩ := SqrtOneSubDivLaw.complex E (1+s) 1 R.one_pos hz (by rwa [add_sub_cancel_left])
  obtain ⟨h2, h2v⟩ := SquareRootDefinedAndNonzero.mul R S T.two_pos h1
  have e1 : 1 - w ^ 2 = 2 * (1 - 1 * (1+s)⁻¹) := by rw [hw]; field_simp; ring
  have hAB : SquareRootDefinedAndNonzero I (a+b) := by
    rcases h with rfl | ⟨_, hi, hr⟩
    · exact squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 (by simpa using ha)
    · exact SquareRootDefinedAndNonzero.of_pos R ⟨by simp, hi, hr⟩
  have e2 : 1 - m * w ^ 2 = 2 * (a+b)⁻¹ * ((a+b*s) * (1+s)⁻¹) := by
    have hAB0 := hAB.2
    rw [hw]
    dsimp only [m]
    field_simp
    ring
  rw [add_sub_cancel_left] at h1v
  refine ⟨hAB, hz, ⟨e1 ▸ h2, by rw [e1, h2v, h1v]⟩, ?_⟩
  rcases h with rfl | ⟨hb, hi, hr⟩
  · obtain ⟨hzi, hzi'⟩ := T.inv _ hz
    obtain ⟨hh, hh'⟩ := SquareRootDefinedAndNonzero.mul R S T.two_pos hzi
    have e : 1 - m * w ^ 2 = 2 * (1+s)⁻¹ := by
      rw [e2]; simp only [add_zero, zero_mul]; rw [mul_assoc, ← mul_assoc _ a, inv_mul_cancel₀ (by simpa using hAB.2), one_mul]
    rw [e, hh']
    have hA0 : I.root a 2 ≠ 0 := by simpa using hAB.ne R
    simp only [zero_mul, add_zero]
    refine ⟨hh, ?_⟩
    rw [mul_assoc, ← mul_assoc (I.root a 2)⁻¹, inv_mul_cancel₀ hA0, one_mul, hzi']
  · have hap : I.lt 0 (a+b) := ⟨by simp, hi, hr⟩
    have hb' : a.im = 0 := by simpa [hb] using hi
    have er : (a+b*s) * (1+s)⁻¹ ∈ Complex.slitPlane ∧
        I.root ((a+b*s) * (1+s)⁻¹) 2 = I.root (a+b*s) 2 * (I.root (1+s) 2)⁻¹ := by
      lift a to ℝ using hb'
      lift b to ℝ using hb
      have hcond : 0 ≤ b ∨ 0 < a-b := by
        by_cases h : 0 ≤ b
        · exact .inl h
        · have hz : 0 < a + b := by simpa using hr
          exact .inr (by linarith)
      have v : ((a-b : ℝ) : ℂ) + (b : ℂ) * (1+s) = (a : ℂ) + b*s := by push_cast; ring
      have q := complex_sqrt_affine_mul_inv (z := 1+s) hcond
        (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.1 hz) (by rwa [v])
      rwa [v] at q
    obtain ⟨h3, h3v⟩ := SquareRootDefinedAndNonzero.mul R S
      (S.mul _ _ T.two_pos (S.inv _ hap)) (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 er.1)
    have hu := (R.mul 2 (a+b)⁻¹ T.two_pos (R.pos _ (S.mul _ _ T.two_pos (S.inv _ hap))).1).2
    rw [e2, h3v, hu, (T.inv _ hAB).2, er.2]
    exact ⟨h3, rfl⟩

/-- Root factors, amplitude derivative, and the written constant root on the sine chart. -/
theorem sine_elliptic_mobius_chart (E : HeadInterpretation ℂ) {a b d e f t : ℂ}
    (hd : d ^ 2 = 1) (h : b = 0 ∨ (b.im = 0 ∧ (a+b).im = 0 ∧ 0 < (a+b).re))
    (hs : d * Complex.sin (e+f*t) ∈ Complex.slitPlane)
    (ha : a + b * (d * Complex.sin (e+f*t)) ∈ Complex.slitPlane) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let s := d * I.sin (e+f*t)
    let w := I.cos (e+f*t) * (1+s)⁻¹
    let m := (b + -a) * (a+b)⁻¹
    SquareRootDefinedAndNonzero I (a+b) ∧ SquareRootDefinedAndNonzero I (1+s) ∧
      (SquareRootDefinedAndNonzero I (1 - w ^ 2) ∧
        I.root (1 - w ^ 2) 2 = I.root 2 2 * (I.root s 2 * (I.root (1+s) 2)⁻¹)) ∧
      (SquareRootDefinedAndNonzero I (1 - m * w ^ 2) ∧ I.root (1 - m * w ^ 2) 2 =
        I.root 2 2 * (I.root (a+b) 2)⁻¹ * (I.root (a+b*s) 2 * (I.root (1+s) 2)⁻¹)) ∧
      HasDerivAt (fun v => I.cos (e+f*v) * (1+d*I.sin (e+f*v))⁻¹) (-(f*d) * (1+s)⁻¹) t := by
  intro I s w m
  have hC := Complex.sin_sq_add_cos_sq (e+f*t)
  have hz : SquareRootDefinedAndNonzero I (1+s) := by
    rw [add_comm]
    exact (BranchCutPointLaws.complex E).add _ _ (EllipticRadicandLaws.complex E).one_pos
      (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 hs)
  have h0 := hz.2
  have hw : w ^ 2 = (1-s)*(1+s)⁻¹ := by
    have hcs : I.cos (e+f*t) ^ 2 = (1-s)*(1+s) := by
      change Complex.cos (e+f*t) ^ 2 = _
      dsimp only [s, I]
      change _ = (1-d*Complex.sin (e+f*t))*(1+d*Complex.sin (e+f*t))
      linear_combination hC + Complex.sin (e+f*t)^2 * hd
    dsimp only [w]
    rw [mul_pow, hcs]
    field_simp
  obtain ⟨ka, kz, kr, km⟩ := sine_elliptic_mobius_roots E h (s := s) (w := w) hs ha hw
  refine ⟨ka,kz,kr,km,?_⟩
  have du : HasDerivAt (fun v => e+f*v) f t := by simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have ds := (du.csin.const_mul d).const_add 1
  refine (du.ccos.fun_mul (ds.fun_inv h0)).congr_deriv ?_
  change 1 + d * Complex.sin (e+f*t) ≠ 0 at h0
  change -Complex.sin (e+f*t)*f*(1+d*Complex.sin (e+f*t))⁻¹ +
    Complex.cos (e+f*t)*(-(d*(Complex.cos (e+f*t)*f))/(1+d*Complex.sin (e+f*t))^2) =
      -(f*d)*(1+d*Complex.sin (e+f*t))⁻¹
  have hi := inv_mul_cancel₀ h0
  rw [div_eq_mul_inv, ← inv_pow]
  generalize (1+d*Complex.sin (e+f*t))⁻¹ = j at *
  linear_combination -f*d*j^2*hC + f*Complex.sin (e+f*t)*j^2*hd +
    (f*Complex.sin (e+f*t)-f*d)*j*hi

end OSR.Toolkit
