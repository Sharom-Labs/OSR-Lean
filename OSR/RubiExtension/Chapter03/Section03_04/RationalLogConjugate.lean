module

public import OSR.RubiExtension.Chapter03.Section03_04.RationalLogOverPole
public import OSR.RubiExtension.Chapter03.Section03_04.ComplexPoleCoverage
import OSR.Toolkit.ComplexSquareRoots
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

/-! # The unfurled pair of logarithmic terms for nonreal quadratic roots -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

/-- In the negative-discriminant case use the two conjugate root letters,
with no real or imaginary projection in the formula. -/
theorem rubiExtension03_04SimplePoleConjugateRoots_holds_complex
    (A b c p e h x : ℂ) (f g : ℝ) (hg : g ≠ 0) (hh : h ≠ 0) (hr : 0 < f/g)
    (hsep : quadratic (f : ℂ) (g : ℂ) (-e/h) ≠ 0)
    (ha : (x-(-e/h)).re ≠ 0)
    (hz₁ : (x-(-e/h))/(Complex.I*ComplexFunctions.sqrt ((f : ℂ)/(g : ℂ))-(-e/h)) ∈ Heads.polyLogPlane)
    (hz₂ : (x-(-e/h))/(-(Complex.I*ComplexFunctions.sqrt ((f : ℂ)/(g : ℂ)))-(-e/h)) ∈ Heads.polyLogPlane)
    (hD : PowerExtension.complex.powDefined (quadratic (f : ℂ) (g : ℂ) x) p)
    (hW : logArgument PowerExtension.complex c 1 f g p x ∈ Complex.slitPlane) :
    let a := -e/h
    let r := Complex.I*ComplexFunctions.sqrt ((f : ℂ)/(g : ℂ))
    let L := logFactor PowerExtension.complex Complex.log A b c 1 f g p
    let Z := fun R t => (t-a)/(R-a)
    let B := fun R t => Complex.log (1-Z R t)
    let E := fun t => Complex.log (ComplexFunctions.sqrt ((t-a)^2))
    HasDerivAt (fun t => ((L t-b*p*(B r t+B (-r) t))*E t-
      b*p*(Heads.complexPolyLog 2 (Z r t)+Heads.complexPolyLog 2 (Z (-r) t)))/h) (L x/(e+h*x)) x := by
  dsimp only
  let a := -e/h
  let r := Complex.I*ComplexFunctions.sqrt ((f : ℂ)/(g : ℂ))
  let L := logFactor PowerExtension.complex Complex.log A b c 1 f g p
  let Z := fun R t => (t-a)/(R-a)
  let B := fun R t => Complex.log (1-Z R t)
  let E := fun t => Complex.log (ComplexFunctions.sqrt ((t-a)^2))
  have ha0 : x ≠ a := by intro he; change (x-a).re ≠ 0 at ha; simp [he, Complex.zero_re] at ha
  have hgc : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg
  have hrs : (ComplexFunctions.sqrt ((f : ℂ)/(g : ℂ)))^2 = (f : ℂ)/(g : ℂ) :=
    Complex.cpow_nat_inv_pow _ (n := 2) (by decide)
  have ef : (f : ℂ) = (g : ℂ)*r*(-r) := by
    rw [show (g : ℂ)*r*(-r) = -(g : ℂ)*r^2 by ring]
    unfold r
    rw [mul_pow, Complex.I_sq, hrs]
    field_simp
  have hfact (t : ℂ) : quadratic (f : ℂ) (g : ℂ) t = (g : ℂ)*(t-r)*(t+r) := by
    unfold quadratic
    calc (f : ℂ)+(g : ℂ)*t^2 = (g : ℂ)*r*(-r)+(g : ℂ)*t^2 := by rw [← ef]
      _ = _ := by ring
  have hr₁ : r ≠ a := by intro he; apply hsep; change quadratic (f : ℂ) (g : ℂ) a = _; rw [hfact, ← he, sub_self, mul_zero, zero_mul]
  have hr₂ : -r ≠ a := by intro he; apply hsep; change quadratic (f : ℂ) (g : ℂ) a = _; rw [hfact, ← he, neg_add_cancel, mul_zero]
  have hq : quadratic (f : ℂ) (g : ℂ) x ≠ 0 := PowerDerivativeLaws.complex.ne_zero _ _ hD
  have hroot₁ : x ≠ r := by intro he; apply hq; rw [hfact, he, sub_self, mul_zero, zero_mul]
  have hroot₂ : x ≠ -r := by intro he; apply hq; rw [hfact, he, neg_add_cancel, mul_zero]
  have dL := hasDerivAt_logFactor_complex (a := A) (b := b) (d := 1) (by simpa using hD) hW
  have dl : HasDerivAt L (b*p*(1/(x-r)+1/(x-(-r)))) x := dL.congr_deriv (by
    rw [show 2*b*p*(g : ℂ)*x/quadratic (f : ℂ) (g : ℂ) x = 2*(b*p)*(g : ℂ)*x/quadratic (f : ℂ) (g : ℂ) x by ring,
      quadratic_log_slope_at_roots hgc ef (add_neg_cancel r) hroot₁ hroot₂]
    ring)
  obtain ⟨hB₁,hG₁⟩ := complex_direct_letter (hasDerivAt_id' x) hr₁ ha0 hz₁
  obtain ⟨hB₂,hG₂⟩ := complex_direct_letter (hasDerivAt_id' x) hr₂ ha0 hz₂
  change HasDerivAt (B r) _ x at hB₁
  change HasDerivAt (B (-r)) _ x at hB₂
  change HasDerivAt (fun t => -Heads.complexPolyLog 2 (Z r t)) (B r x*1/(x-a)) x at hG₁
  change HasDerivAt (fun t => -Heads.complexPolyLog 2 (Z (-r) t)) (B (-r) x*1/(x-a)) x at hG₂
  have hE : HasDerivAt E (1/(x-a)) x := complex_log_root_sq ((hasDerivAt_id' x).sub_const a) ha
  have hB := (hB₁.add hB₂).const_mul (b*p)
  have hG := (hG₁.add hG₂).const_mul (b*p)
  have hp := (((dl.sub hB).mul hE).add hG).div_const h
  convert hp using 1
  · funext t
    change ((L t-b*p*(B r t+B (-r) t))*E t-
      b*p*(Heads.complexPolyLog 2 (Z r t)+Heads.complexPolyLog 2 (Z (-r) t)))/h =
      ((L t-b*p*(B r t+B (-r) t))*E t+
        b*p*(-Heads.complexPolyLog 2 (Z r t)-Heads.complexPolyLog 2 (Z (-r) t)))/h
    ring
  · have ea : h*(x-a) = e+h*x := by dsimp [a]; field_simp; ring
    rw [← ea]
    simp only [Pi.sub_apply, Pi.add_apply, div_eq_mul_inv, mul_inv_rev]
    ring

/-- The direct pair introduces no dilogarithm cut for real coordinates
away from the affine pole, even though this is still a complex formula. -/
theorem conjugate_letters_on_real_line (a x s : ℝ) (hx : x ≠ a) (hs : s ≠ 0) :
    ((x : ℂ)-a)/(Complex.I*(s : ℂ)-a) ∈ Heads.polyLogPlane ∧
    ((x : ℂ)-a)/(-(Complex.I*(s : ℂ))-a) ∈ Heads.polyLogPlane := by
  have h (v : ℂ) (hv : v.im ≠ 0) : ((x : ℂ)-a)/v ∈ Heads.polyLogPlane := by
    refine .inl ?_
    have hv0 : v ≠ 0 := by intro he; exact hv (he ▸ Complex.zero_im)
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.sub_re, Complex.sub_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (sub_ne_zero.2 hx) (div_ne_zero (neg_ne_zero.2 hv) (Complex.normSq_pos.2 hv0).ne')
  exact ⟨h _ (by simpa [Complex.sub_im, Complex.mul_im] using hs),
    h _ (by simpa [Complex.sub_im, Complex.mul_im] using neg_ne_zero.2 hs)⟩

end OSR.RubiExtension.Logarithms
