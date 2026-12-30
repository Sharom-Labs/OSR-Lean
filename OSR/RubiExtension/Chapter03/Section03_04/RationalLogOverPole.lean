module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
public import OSR.RubiExtension.Chapter03.Section03_04.RationalLogComplexCharts
public import OSR.RubiExtension.Chapter03.Section03_04.RationalLogRealCharts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Toolkit.UniqueSquareRoots

@[expose] public noncomputable section

/-! # The simple pole with a factored quadratic logarithmic derivative -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower Filter Topology

theorem complex_log_root_sq {T : ℂ → ℂ} {x τ : ℂ} (hT : HasDerivAt T τ x)
    (h : (T x).re ≠ 0) :
    HasDerivAt (fun t => Complex.log (ComplexFunctions.sqrt ((T t)^2))) (τ/T x) x := by
  have hc := Complex.continuous_re.continuousAt.comp hT.continuousAt
  rcases h.lt_or_gt with h | h
  · have hcut : -T x ∈ Complex.slitPlane := .inl (by simpa using neg_pos.2 h)
    have d := (Complex.hasDerivAt_log hcut).comp x hT.neg
    refine (d.congr_deriv ?_).congr_of_eventuallyEq ?_
    · change (-T x)⁻¹ * -τ = _
      rw [inv_neg, neg_mul_neg]; ring
    · filter_upwards [hc (Iio_mem_nhds h)] with t ht
      have hs : ComplexFunctions.sqrt ((T t)^2) = -T t :=
        OSR.Toolkit.complex_sqrt_unique (by simpa using neg_pos.2 ht) (neg_sq _)
      change Complex.log (ComplexFunctions.sqrt ((T t)^2)) = Complex.log (-T t)
      rw [hs]
  · have hcut : T x ∈ Complex.slitPlane := .inl h
    have d := (Complex.hasDerivAt_log hcut).comp x hT
    refine (d.congr_deriv ?_).congr_of_eventuallyEq ?_
    · ring
    · filter_upwards [hc (Ioi_mem_nhds h)] with t ht
      change Complex.log (ComplexFunctions.sqrt ((T t)^2)) = Complex.log (T t)
      rw [OSR.Toolkit.complex_sqrt_unique ht rfl]

/-- The complex counterpart with both pole-pair terms in `x`. -/
theorem complex_quadratic_log_simple_pole
    (A b c f g p a r x : ℂ) (hg : g ≠ 0) (hf : f = g*r*(-r))
    (ha : (x-a).re ≠ 0) (hr₁ : r ≠ a) (hr₂ : -r ≠ a)
    (hz₁ : ((x-a)/(r-a)).re ≠ 1) (hz₂ : ((x-a)/(-r-a)).re ≠ 1)
    (hD : PowerExtension.complex.powDefined (quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c 1 f g p x ∈ Complex.slitPlane) :
    let L := logFactor PowerExtension.complex Complex.log A b c 1 f g p
    let Z := fun R t => (t-a)/(R-a)
    let S := fun R t => ComplexFunctions.sqrt ((1-Z R t)^2)
    let M := fun R t => (1+Z R t+S R t)/2
    let B := fun R t => Complex.log (1-Z R t/(M R t)^2)+Complex.log (M R t)
    let G := fun R t => -(1-Z R t)/S R t * Heads.complexPolyLog 2 (Z R t/(M R t)^2)+
      (Complex.log (M R t))^2/2
    HasDerivAt (fun t => (L t-b*p*(B r t+B (-r) t))*Complex.log (ComplexFunctions.sqrt ((t-a)^2)) +
      b*p*(G r t+G (-r) t)) (L x/(x-a)) x := by
  dsimp only
  let L := logFactor PowerExtension.complex Complex.log A b c 1 f g p
  let Z := fun R t => (t-a)/(R-a)
  let S := fun R t => ComplexFunctions.sqrt ((1-Z R t)^2)
  let M := fun R t => (1+Z R t+S R t)/2
  let B := fun R t => Complex.log (1-Z R t/(M R t)^2)+Complex.log (M R t)
  let G := fun R t => -(1-Z R t)/S R t * Heads.complexPolyLog 2 (Z R t/(M R t)^2)+
    (Complex.log (M R t))^2/2
  let E := fun t => Complex.log (ComplexFunctions.sqrt ((t-a)^2))
  have ha0 : x ≠ a := by intro he; simp [he, Complex.zero_re] at ha
  have hq : quadratic f g x ≠ 0 := PowerDerivativeLaws.complex.ne_zero _ _ hD
  have hfact : quadratic f g x = g*(x-r)*(x+r) := by rw [quadratic, hf]; ring
  have hroot₁ : x ≠ r := by
    intro he; apply hq; rw [hfact, he, sub_self, mul_zero, zero_mul]
  have hroot₂ : x ≠ -r := by
    intro he; apply hq; rw [hfact, he, neg_add_cancel, mul_zero]
  have dL := hasDerivAt_logFactor_complex (a := A) (b := b) (d := 1) (by simpa using hD) hW
  have dl : HasDerivAt L (b*p*(1/(x-r)+1/(x-(-r)))) x := dL.congr_deriv (by
    rw [show 2*b*p*g*x/quadratic f g x = 2*(b*p)*g*x/quadratic f g x by ring,
      quadratic_log_slope_at_roots hg hf (add_neg_cancel r) hroot₁ hroot₂]
    ring)
  obtain ⟨hB₁,hG₁⟩ := folded_complex_pole_pair (hasDerivAt_id' x) hr₁ ha0 hroot₁ hz₁
  obtain ⟨hB₂,hG₂⟩ := folded_complex_pole_pair (hasDerivAt_id' x) hr₂ ha0 hroot₂ hz₂
  change HasDerivAt (B r) _ x at hB₁
  change HasDerivAt (B (-r)) _ x at hB₂
  change HasDerivAt (G r) (B r x*1/(x-a)) x at hG₁
  change HasDerivAt (G (-r)) (B (-r) x*1/(x-a)) x at hG₂
  have hE : HasDerivAt E (1/(x-a)) x := complex_log_root_sq ((hasDerivAt_id' x).sub_const a) ha
  have hB := (hB₁.add hB₂).const_mul (b*p)
  have hG := (hG₁.add hG₂).const_mul (b*p)
  apply (((dl.sub hB).mul hE).add hG).congr_deriv
  change (b*p*(1/(x-r)+1/(x-(-r)))-b*p*(1/(x-r)+1/(x-(-r))))*E x +
    (L x-b*p*(B r x+B (-r) x))*(1/(x-a))+b*p*(B r x*1/(x-a)+B (-r) x*1/(x-a)) = _
  ring

/-- The coefficients of the written simple-pole rule give two real roots.
Its square-root folds implement the real absolute values. -/
theorem rubiExtension03_04SimplePoleRealRoots_holds_real
    (A b c f g p e h x : ℝ) (hg : g ≠ 0) (hh : h ≠ 0)
    (hr : 0 < -f/g) (hsep : quadratic f g (-e/h) ≠ 0)
    (ha : e+h*x ≠ 0) (hD : PowerExtension.real.powDefined (quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c 1 f g p x) :
    let a := -e/h
    let r := Real.sqrt (-f/g)
    let L := logFactor PowerExtension.real Real.log A b c 1 f g p
    let Z := fun R t => (t-a)/(R-a)
    let S := fun R t => Real.sqrt ((1-Z R t)^2)
    let M := fun R t => (1+Z R t+S R t)/2
    let B := fun R t => Real.log (1-Z R t/(M R t)^2)+Real.log (M R t)
    let G := fun R t => -(1-Z R t)/S R t * Heads.realPolyLog 2 (Z R t/(M R t)^2)+
      (Real.log (M R t))^2/2
    HasDerivAt (fun t => ((L t-b*p*(B r t+B (-r) t))*Real.log (Real.sqrt ((t-a)^2)) +
      b*p*(G r t+G (-r) t))/h) (L x/(e+h*x)) x := by
  dsimp only
  let a := -e/h
  let r := Real.sqrt (-f/g)
  have er : r^2 = -f/g := Real.sq_sqrt hr.le
  have ef : f = g*r*(-r) := by rw [show g*r*(-r) = -g*r^2 by ring, er]; field_simp
  have ea (t : ℝ) : h*(t-a) = e+h*t := by dsimp [a]; field_simp; ring
  have ha' : x ≠ a := by intro he; apply ha; rw [← ea, he, sub_self, mul_zero]
  have efac (t : ℝ) : quadratic f g t = g*(t-r)*(t+r) := by rw [quadratic, ef]; ring
  have h₁ : r ≠ a := by intro he; apply hsep; change quadratic f g a = _; rw [efac, ← he, sub_self, mul_zero, zero_mul]
  have h₂ : -r ≠ a := by intro he; apply hsep; change quadratic f g a = _; rw [efac, ← he, neg_add_cancel, mul_zero]
  simp only [Real.sqrt_sq_eq_abs]
  apply ((real_quadratic_log_simple_pole A b c f g p a r x hg ef ha' h₁ h₂ hD hW).div_const h).congr_deriv
  rw [← ea, div_div, mul_comm (x-a) h]

/-- The same written rule on complex chart neighborhoods. -/
theorem rubiExtension03_04SimplePoleRealRoots_holds_complex
    (A b c p e h x : ℂ) (f g : ℝ) (hg : g ≠ 0) (hh : h ≠ 0)
    (hr : 0 < -f/g) (hsep : quadratic (f : ℂ) (g : ℂ) (-e/h) ≠ 0)
    (ha : (x-(-e/h)).re ≠ 0)
    (hz₁ : ((x-(-e/h))/(ComplexFunctions.sqrt (-(f : ℂ)/(g : ℂ))-(-e/h))).re ≠ 1)
    (hz₂ : ((x-(-e/h))/(-ComplexFunctions.sqrt (-(f : ℂ)/(g : ℂ))-(-e/h))).re ≠ 1)
    (hD : PowerExtension.complex.powDefined (quadratic (f : ℂ) (g : ℂ) x) p)
    (hW : logArgument PowerExtension.complex c 1 f g p x ∈ Complex.slitPlane) :
    let a := -e/h
    let r := ComplexFunctions.sqrt (-(f : ℂ)/(g : ℂ))
    let L := logFactor PowerExtension.complex Complex.log A b c 1 f g p
    let Z := fun R t => (t-a)/(R-a)
    let S := fun R t => ComplexFunctions.sqrt ((1-Z R t)^2)
    let M := fun R t => (1+Z R t+S R t)/2
    let B := fun R t => Complex.log (1-Z R t/(M R t)^2)+Complex.log (M R t)
    let G := fun R t => -(1-Z R t)/S R t * Heads.complexPolyLog 2 (Z R t/(M R t)^2)+
      (Complex.log (M R t))^2/2
    HasDerivAt (fun t => ((L t-b*p*(B r t+B (-r) t))*Complex.log (ComplexFunctions.sqrt ((t-a)^2)) +
      b*p*(G r t+G (-r) t))/h) (L x/(e+h*x)) x := by
  dsimp only
  let a := -e/h
  let r := ComplexFunctions.sqrt (-(f : ℂ)/(g : ℂ))
  have er : r^2 = -(f : ℂ)/(g : ℂ) := Complex.cpow_nat_inv_pow _ (n := 2) (by decide)
  have hgc : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg
  have ef : (f : ℂ) = (g : ℂ)*r*(-r) := by rw [show (g : ℂ)*r*(-r) = -(g : ℂ)*r^2 by ring, er]; field_simp
  have ea (t : ℂ) : h*(t-a) = e+h*t := by dsimp [a]; field_simp; ring
  have efac (t : ℂ) : quadratic (f : ℂ) (g : ℂ) t = (g : ℂ)*(t-r)*(t+r) := by
    unfold quadratic
    calc (f : ℂ)+(g : ℂ)*t^2 = (g : ℂ)*r*(-r)+(g : ℂ)*t^2 := by rw [← ef]
      _ = _ := by ring
  have h₁ : r ≠ a := by intro he; apply hsep; change quadratic (f : ℂ) (g : ℂ) a = _; rw [efac, ← he, sub_self, mul_zero, zero_mul]
  have h₂ : -r ≠ a := by intro he; apply hsep; change quadratic (f : ℂ) (g : ℂ) a = _; rw [efac, ← he, neg_add_cancel, mul_zero]
  apply ((complex_quadratic_log_simple_pole A b c f g p a r x hgc ef ha h₁ h₂ hz₁ hz₂ hD hW).div_const h).congr_deriv
  rw [← ea, div_div, mul_comm (x-a) h]

end OSR.RubiExtension.Logarithms
