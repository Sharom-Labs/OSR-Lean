module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
public import OSR.RubiExtension.Chapter03.Section03_04.RationalLogCoincident
import OSR.RubiExtension.Chapter03.Section03_04.RationalLogOverPole

@[expose] public noncomputable section

/-! # A double logarithmic root against a different simple pole -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

private theorem zero_root_slope {K : Type} [Field K] {x g β : K}
    (hn : quadratic 0 g x ≠ 0) : 2*β*g*x/quadratic 0 g x = (2*β)*1/x := by
  have hg : g ≠ 0 := by intro h; simp [quadratic,h] at hn
  have hx : x ≠ 0 := by intro h; simp [quadratic,h] at hn
  simp only [quadratic, zero_add]
  field_simp

/-- The real log slope has one letter with twice the residue. -/
theorem rubiExtension03_04SimplePoleDoubleLogRoot_holds_real
    (A b c g p e h x : ℝ) (he : e ≠ 0) (hh : h ≠ 0) (ha : e+h*x ≠ 0)
    (hD : PowerExtension.real.powDefined (quadratic 0 g x) p)
    (hW : 0 < logArgument PowerExtension.real c 1 0 g p x) :
    let a := -e/h
    let L := logFactor PowerExtension.real Real.log A b c 1 0 g p
    let Z := fun t => (t-a)/(-a)
    let S := fun t => Real.sqrt ((1-Z t)^2)
    let M := fun t => (1+Z t+S t)/2
    let B := fun t => Real.log (1-Z t/(M t)^2)+Real.log (M t)
    let G := fun t => -(1-Z t)/S t * Heads.realPolyLog 2 (Z t/(M t)^2)+
      (Real.log (M t))^2/2
    let E := fun t => Real.log (Real.sqrt ((t-a)^2))
    HasDerivAt (fun t => ((L t-2*b*p*B t)*E t+2*b*p*G t)/h) (L x/(e+h*x)) x := by
  dsimp only
  let a := -e/h
  let L := logFactor PowerExtension.real Real.log A b c 1 0 g p
  let E := fun t : ℝ => Real.log |t-a|
  have ha0 : a ≠ 0 := div_ne_zero (neg_ne_zero.2 he) hh
  have ea (t : ℝ) : h*(t-a) = e+h*t := by dsimp [a]; field_simp; ring
  have ha' : x ≠ a := by intro he; apply ha; rw [← ea, he, sub_self, mul_zero]
  have hq := PowerDerivativeLaws.real.ne_zero _ _ hD
  have hx : x ≠ 0 := by intro he; simp [he, quadratic] at hq
  have dL := hasDerivAt_logFactor_real (a := A) (b := b) (d := 1) (by simpa using hD) hW
  have dl : HasDerivAt L ((2*b*p)*1/(x-0)) x := by
    apply dL.congr_deriv
    rw [sub_zero, show 2*b*p*g*x/quadratic 0 g x = 2*(b*p)*g*x/quadratic 0 g x by ring,
      zero_root_slope (β := b*p) hq]; ring
  have dE : HasDerivAt E (1/(x-a)) x := by
    have he' := (Real.hasDerivAt_log (sub_ne_zero.2 ha')).comp x ((hasDerivAt_id' x).sub_const a)
    simpa [E, Real.log_abs, Function.comp_def, one_div] using he'
  obtain ⟨dB,dG⟩ := folded_real_pole_pair (hasDerivAt_id' x) (Ne.symm ha0) ha' hx
  simp only [Real.sqrt_sq_eq_abs]
  simp only [zero_sub] at dB dG
  have d := (simple_pole_correction (T := id) (τ := 1) (a := a) (b := 0) (β := 2*b*p) dl dB dE (dG.congr_deriv (by simp [div_eq_mul_inv, mul_assoc]))).div_const h
  apply d.congr_deriv
  change L x*1/(x-a)/h = L x/(e+h*x)
  rw [← ea]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]; ring

/-- The complex logarithm retains its written branch across the double-root reduction. -/
theorem rubiExtension03_04SimplePoleDoubleLogRoot_holds_complex
    (A b c g p e h x : ℂ) (he : e ≠ 0) (hh : h ≠ 0)
    (ha : (x-(-e/h)).re ≠ 0) (hz : ((x-(-e/h))/(-(-e/h))).re ≠ 1)
    (hD : PowerExtension.complex.powDefined (quadratic 0 g x) p)
    (hW : logArgument PowerExtension.complex c 1 0 g p x ∈ Complex.slitPlane) :
    let a := -e/h
    let L := logFactor PowerExtension.complex Complex.log A b c 1 0 g p
    let Z := fun t => (t-a)/(-a)
    let S := fun t => ComplexFunctions.sqrt ((1-Z t)^2)
    let M := fun t => (1+Z t+S t)/2
    let B := fun t => Complex.log (1-Z t/(M t)^2)+Complex.log (M t)
    let G := fun t => -(1-Z t)/S t * Heads.complexPolyLog 2 (Z t/(M t)^2)+
      (Complex.log (M t))^2/2
    let E := fun t => Complex.log (ComplexFunctions.sqrt ((t-a)^2))
    HasDerivAt (fun t => ((L t-2*b*p*B t)*E t+2*b*p*G t)/h) (L x/(e+h*x)) x := by
  dsimp only
  let a := -e/h
  let L := logFactor PowerExtension.complex Complex.log A b c 1 0 g p
  have ha0 : a ≠ 0 := div_ne_zero (neg_ne_zero.2 he) hh
  have ea (t : ℂ) : h*(t-a) = e+h*t := by dsimp [a]; field_simp; ring
  have ha' : x ≠ a := by intro he; simp [a,he,Complex.zero_re] at ha
  have hq := PowerDerivativeLaws.complex.ne_zero _ _ hD
  have hx : x ≠ 0 := by intro he; simp [he, quadratic] at hq
  have dL := hasDerivAt_logFactor_complex (a := A) (b := b) (d := 1) (by simpa using hD) hW
  have dl : HasDerivAt L ((2*b*p)*1/(x-0)) x := by
    apply dL.congr_deriv
    rw [sub_zero, show 2*b*p*g*x/quadratic 0 g x = 2*(b*p)*g*x/quadratic 0 g x by ring,
      zero_root_slope (β := b*p) hq]; ring
  have dE := complex_log_root_sq ((hasDerivAt_id' x).sub_const a) ha
  obtain ⟨dB,dG⟩ := folded_complex_pole_pair (hasDerivAt_id' x) (Ne.symm ha0) ha' hx (by simpa only [zero_sub] using hz)
  simp only [zero_sub] at dB dG
  have d := (simple_pole_correction (T := id) (τ := 1) (a := a) (b := 0) (β := 2*b*p) dl dB dE (dG.congr_deriv (by simp [div_eq_mul_inv, mul_assoc]))).div_const h
  apply d.congr_deriv
  change L x*1/(x-a)/h = L x/(e+h*x)
  rw [← ea]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]; ring

end OSR.RubiExtension.Logarithms
