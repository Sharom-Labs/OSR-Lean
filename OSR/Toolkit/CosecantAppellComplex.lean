module

public import OSR.Toolkit.AppellF1Calc
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem half_not_nonpositive_integer {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {a : 𝕜}
    (ha : a = (2:𝕜)⁻¹ ∨ a = 3*(2:𝕜)⁻¹) : ¬IsNonpositiveInteger a := by
  intro ⟨n,hn⟩
  have he : 2*a = -2*(n:𝕜) := by rw [hn]; ring
  rcases ha with h|h
  · rw [h, show (2:𝕜)*2⁻¹=1 by norm_num] at he
    have hi : (1:ℤ) = -2*(n:ℤ) := by exact_mod_cast he
    omega
  · rw [h, show (2:𝕜)*(3*2⁻¹)=3 by norm_num] at he
    have hi : (3:ℤ) = -2*(n:ℤ) := by exact_mod_cast he
    omega

/-- The primitive for the two normalized binomial powers with a constant and quadratic weight. -/
private theorem hasDerivAt_even_appell {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}
    (H : AppellF1DerivativeLaws I P F Off) {m n r q c d y : 𝕜}
    (hR : Off (r*y^2)) (hW : Off (q*y^2)) :
    HasDerivAt (fun u => c*(u*F (2⁻¹) (-m) n (r*u^2) (q*u^2)) +
      d*(u^3/3*F (3*2⁻¹) (-m) n (r*u^2) (q*u^2)))
      ((c+d*y^2)*(P.pow (1-r*y^2) m * P.pow (1-q*y^2) (-n))) y := by
  have hd2 := (hasDerivAt_id' y).fun_pow 2
  have h1 : HasDerivAt (fun u : 𝕜 => u) ((2:𝕜)⁻¹*2) y := by
    simpa using hasDerivAt_id' y
  have e1 : y * (2*y) = (2:𝕜)*y^2 := by ring
  have e3 : y^3/3*(2*y) = (2*y^2/3)*y^2 := by ring
  have h3' : HasDerivAt (fun u : 𝕜 => u^3/3) ((3*(2:𝕜)⁻¹)*(2*y^2/3)) y := by
    convert (((hasDerivAt_id' y).fun_pow 3).div_const 3) using 1; ring
  have d1 := H.hasDerivAt_mul_left (w := fun u => u^2) (a := (2:𝕜)⁻¹) (b₁ := -m) (b₂ := n)
    (k₁ := r) (k₂ := q) (half_not_nonpositive_integer (.inl rfl)) (.inl hR)
    (.inl hW) h1 (by simpa using hd2) e1
  have d3 := H.hasDerivAt_mul_left (w := fun u => u^2) (a := 3*(2:𝕜)⁻¹) (b₁ := -m) (b₂ := n)
    (k₁ := r) (k₂ := q) (half_not_nonpositive_integer (.inr rfl)) (.inl hR)
    (.inl hW) h3' (by simpa using hd2) e3
  simp only [one_mul,neg_neg] at d1 d3
  exact ((d1.const_mul c).add (d3.const_mul d)).congr_deriv (by ring)


private theorem hasDerivAt_cosecant_coordinate_complex {e f t σ : ℂ}
    (hσ : σ^2 = 1) (hs : Complex.sin (e+f*t) ≠ 0)
    (hr : (1+σ*(Complex.sin (e+f*t))⁻¹)/2 ∈ Complex.slitPlane) :
    let Z := fun v => (Complex.sin (e+f*v))⁻¹
    let Q := fun v => Complex.cos (e+f*v)*Z v
    let R := fun v => (1+σ*Z v)/2
    let u := fun v => Q v/ComplexFunctions.sqrt (R v)
    u t^2 = 2*(σ*Z t-1) ∧ HasDerivAt u (-(σ*f)*Z t*ComplexFunctions.sqrt (R t)) t := by
  dsimp only
  let s := Complex.sin (e+f*t)
  let c := Complex.cos (e+f*t)
  let z := s⁻¹
  let q := c*z
  let R := (1+σ*z)/2
  let r := ComplexFunctions.sqrt R
  have hr0 : r ≠ 0 := complex_sqrt_ne_zero hr
  have hr2 : r^2 = R := by simp [r, ComplexFunctions.sqrt]
  have hs0 : s ≠ 0 := hs
  have htrig : s^2+c^2 = 1 := Complex.sin_sq_add_cos_sq _
  have hq : q^2 = z^2-1 := by
    dsimp only [q,z]; field_simp [hs0]
    linear_combination htrig
  refine ⟨?_,?_⟩
  · change (q/r)^2 = _
    rw [div_pow,hr2,hq]
    apply (div_eq_iff (Complex.slitPlane_ne_zero hr)).2
    change z^2-1 = _ * R
    dsimp only [R]
    linear_combination -z^2*hσ
  · have du : HasDerivAt (fun v : ℂ => e+f*v) f t := by
      simpa using ((hasDerivAt_id' t).const_mul f).const_add e
    have ds := (Complex.hasDerivAt_sin (e+f*t)).comp t du
    have dc := (Complex.hasDerivAt_cos (e+f*t)).comp t du
    have dz : HasDerivAt (fun v => (Complex.sin (e+f*v))⁻¹) (-f*z*q) t := by
      refine (ds.inv hs).congr_deriv ?_
      change -(c*f)/s^2 = _
      dsimp [z,q]; ring
    have dq : HasDerivAt (fun v => Complex.cos (e+f*v)*(Complex.sin (e+f*v))⁻¹) (-f*z^2) t := by
      refine (dc.mul dz).congr_deriv ?_
      change -s*f*z+c*(-f*z*q) = _
      dsimp only [q,z]; field_simp [hs0]
      linear_combination -f*htrig
    have droot := (complex_root_sq_eq_and_hasDerivAt R ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl hr⟩ hr0).2
    have dr := droot.comp t (((dz.const_mul σ).const_add 1).div_const 2)
    refine (dq.div dr hr0).congr_deriv ?_
    change ((-f*z^2)*r-q*((2*r)⁻¹*(σ*(-f*z*q)/2)))/r^2 = -(σ*f)*z*r
    field_simp [hr0]
    rw [hq, show r^4=(r^2)^2 by ring, hr2]
    dsimp only [R]
    ring_nf
    rw [show σ^3 = σ by rw [pow_succ,hσ,one_mul],hσ]
    ring

/-- The complex Appell charts for either signed cosecant half-angle. The ratio of the original
power and the normalized binomial power is differentiated directly, so no branch identity
for powers of a product is assumed. -/
theorem hasDerivAt_cosecant_appell_complex {E : HeadInterpretation ℂ}
    (H : AppellF1DerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) appellF1 (fun z => 1-z ∈ Complex.slitPlane))
    {a b c d e f m σ t : ℂ} (hσ : σ^2 = 1) (hf : f ≠ 0) (hA : a+σ*b ≠ 0)
    (hs : Complex.sin (e+f*t) ≠ 0)
    (hU : (PowerExtension.complexWithHeads E).powDefined (a+b*(Complex.sin (e+f*t))⁻¹) m)
    (hG : (a+b*(Complex.sin (e+f*t))⁻¹)/(a+σ*b) ∈ Complex.slitPlane)
    (hR : (1+σ*(Complex.sin (e+f*t))⁻¹)/2 ∈ Complex.slitPlane) :
    let Z := fun v => (Complex.sin (e+f*v))⁻¹
    let R := fun v => (1+σ*Z v)/2
    let u := fun v => Complex.cos (e+f*v)*Z v/ComplexFunctions.sqrt (R v)
    let U := fun v => a+b*Z v
    let A := a+σ*b
    let G := fun v => U v/A
    let r := -σ*b/(2*A)
    let q := -1/4
    let C := c+σ*d
    let D := σ*d/2
    let F := fun a w => appellF1 a (-m) (2⁻¹) (r*w^2) (q*w^2)
    (1-r*(u t)^2 ∈ Complex.slitPlane ∧ 1-q*(u t)^2 ∈ Complex.slitPlane) ∧
    HasDerivAt (fun v => (-σ/f) * ((U v)^m/(G v)^m) *
      (C*(u v*F (2⁻¹) (u v))+ D*((u v)^3/3*F (3*2⁻¹) (u v))))
      (Z t*(U t)^m*(c+d*Z t)) t := by
  dsimp only
  let Z := fun v => (Complex.sin (e+f*v))⁻¹
  let R := fun v => (1+σ*Z v)/2
  let u := fun v => Complex.cos (e+f*v)*Z v/ComplexFunctions.sqrt (R v)
  let U := fun v => a+b*Z v
  let A := a+σ*b
  let G := fun v => U v/A
  let r := -σ*b/(2*A)
  let q : ℂ := -1/4
  let C := c+σ*d
  let D := σ*d/2
  obtain ⟨hu,du⟩ := hasDerivAt_cosecant_coordinate_complex hσ hs hR
  change (u t)^2 = 2*(σ*Z t-1) at hu
  have eG : 1-r*(u t)^2 = G t := by
    rw [hu]; dsimp only [r,G,U,A]; field_simp [hA]; linear_combination b*(Complex.sin (e+f*t))⁻¹*hσ
  have eR : 1-q*(u t)^2 = R t := by rw [hu]; dsimp [q,R]; ring
  have h₁ : 1-r*(u t)^2 ∈ Complex.slitPlane := eG ▸ hG
  have h₂ : 1-q*(u t)^2 ∈ Complex.slitPlane := eR ▸ hR
  have dF := (hasDerivAt_even_appell H (m := m) (n := (2:ℂ)⁻¹) (c := C) (d := D) h₁ h₂).comp t du
  have dp : HasDerivAt (fun v : ℂ => e+f*v) f t := by
    simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have ds : HasDerivAt (fun v => Complex.sin (e+f*v)) (Complex.cos (e+f*t)*f) t :=
    (Complex.hasDerivAt_sin (e+f*t)).comp (h := fun v => e+f*v) t dp
  have dz := ds.inv hs
  have dU := (dz.const_mul b).const_add a
  have dG := dU.div_const A
  have K := PowerDerivativeLaws.complexWithHeads E
  have duM := K.hasDerivAt_comp_div (f := U) (t := t) (p := m) hU dU
  have dgM := K.hasDerivAt_comp_div (f := G) (t := t) (p := m) (Or.inl hG) dG
  have hg0 : G t^m ≠ 0 := Complex.cpow_ne_zero_iff.2 (.inl (Complex.slitPlane_ne_zero hG))
  have hu0 : U t ≠ 0 := K.ne_zero _ _ hU
  have dRatio : HasDerivAt (fun v => U v^m/G v^m) 0 t := by
    refine (duM.div dgM hg0).congr_deriv ?_
    change (m*U t^m*_/(U t)*G t^m - U t^m*(m*G t^m*(_/A)/(G t)))/(G t^m)^2 = _
    simp only [G, div_div_eq_mul_div,div_eq_mul_inv,mul_inv,inv_inv]
    field_simp [hu0,hA]
    rw [div_self (show A ≠ 0 from hA)]
    simp
  refine ⟨⟨h₁,h₂⟩,(((dRatio.const_mul (-σ/f)).mul dF).congr_deriv ?_)⟩
  change -σ/f*0*_ + (-σ/f*(U t^m/G t^m))*(((C+D*(u t)^2)*
      ((1-r*(u t)^2)^m*(1-q*(u t)^2)^(-(2:ℂ)⁻¹)))*(-(σ*f)*Z t*ComplexFunctions.sqrt (R t))) = _
  rw [mul_zero,zero_mul,zero_add,eG,eR,Complex.cpow_neg,← ComplexFunctions.sqrt]
  have er : ComplexFunctions.sqrt (R t) ≠ 0 := complex_sqrt_ne_zero hR
  have ew : C+D*(u t)^2 = c+d*Z t := by rw [hu]; dsimp only [C,D]; linear_combination d*Z t*hσ
  rw [ew]
  calc
    _ = σ^2*(Z t*U t^m*(c+d*Z t)) := by
      generalize U t^m = x
      generalize hG0 : G t^m = y at hg0 ⊢
      generalize hR0 : ComplexFunctions.sqrt (R t) = w at er ⊢
      field_simp [hf,er,hg0]
    _ = _ := by rw [hσ,one_mul]

end OSR.Toolkit
