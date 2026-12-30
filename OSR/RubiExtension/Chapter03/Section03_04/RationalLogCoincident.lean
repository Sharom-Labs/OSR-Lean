module

public import OSR.RubiExtension.Chapter03.Section03_04.RationalLogOverPole
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

/-! # A pole which is also a root of the logarithmic quadratic -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower Filter Topology

section Generic

variable {K : Type} [NontriviallyNormedField K] [CharZero K] {L E B G : K → K}
variable {x R r β : K}

private theorem combine_coincident
    (hL : HasDerivAt L (β*(R+r)) x) (hE : HasDerivAt E R x)
    (hB : HasDerivAt B r x) (hG : HasDerivAt G (B x*R) x) :
    HasDerivAt (fun t => (L t-β*B t)*E t-β*(E t)^2/2+β*G t) (L x*R) x := by
  have h₁ := ((hL.sub (hB.const_mul β)).mul hE).sub (((hE.pow 2).const_mul β).div_const 2)
  have h := h₁.add (hG.const_mul β)
  apply h.congr_deriv
  simp only [Pi.sub_apply]
  norm_num; ring

private theorem source_factor (e h f g : K) (hh : h ≠ 0)
    (hf : quadratic f g (-e/h) = 0) :
    f = g*(-e/h)*(-(-e/h)) ∧ ∀ t : K, h*(t-(-e/h)) = e+h*t := by
  constructor
  · unfold quadratic at hf
    linear_combination hf
  · intro t; field_simp; ring

end Generic

/-- A real simple pole at one of two distinct roots of the quadratic. -/
theorem rubiExtension03_04SimplePoleAtRoot_holds_real
    (A b c f g p e h x : ℝ) (he : e ≠ 0) (hh : h ≠ 0)
    (hf : quadratic f g (-e/h) = 0)
    (hD : PowerExtension.real.powDefined (quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c 1 f g p x) :
    let a := -e/h
    let L := logFactor PowerExtension.real Real.log A b c 1 f g p
    let Z := fun t => (t-a)/(-a-a)
    let S := fun t => Real.sqrt ((1-Z t)^2)
    let M := fun t => (1+Z t+S t)/2
    let B := fun t => Real.log (1-Z t/(M t)^2)+Real.log (M t)
    let G := fun t => -(1-Z t)/S t * Heads.realPolyLog 2 (Z t/(M t)^2)+
      (Real.log (M t))^2/2
    let E := fun t => Real.log (Real.sqrt ((t-a)^2))
    HasDerivAt (fun t => ((L t-b*p*B t)*E t-b*p*(E t)^2/2+b*p*G t)/h) (L x/(e+h*x)) x := by
  dsimp only
  let a := -e/h
  let L := logFactor PowerExtension.real Real.log A b c 1 f g p
  let E := fun t : ℝ => Real.log |t-a|
  obtain ⟨ef,ea⟩ := source_factor e h f g hh hf
  have hq : quadratic f g x ≠ 0 := PowerDerivativeLaws.real.ne_zero _ _ hD
  have hfact (t : ℝ) : quadratic f g t = g*(t-a)*(t+a) := by rw [quadratic, ef]; ring
  have hg : g ≠ 0 := by intro hzero; apply hq; rw [hfact, hzero, zero_mul, zero_mul]
  have ha : x ≠ a := by intro he; apply hq; rw [hfact, he, sub_self, mul_zero, zero_mul]
  have hb : x ≠ -a := by intro he; apply hq; rw [hfact, he, neg_add_cancel, mul_zero]
  have hsep : -a ≠ a := by
    have ha0 : a ≠ 0 := div_ne_zero (neg_ne_zero.2 he) hh
    intro heq; exact ha0 (by linarith)
  have dL := hasDerivAt_logFactor_real (a := A) (b := b) (d := 1) (by simpa using hD) hW
  have dl : HasDerivAt L (b*p*(1/(x-a)+1/(x-(-a)))) x := dL.congr_deriv (by
    rw [show 2*b*p*g*x/quadratic f g x = 2*(b*p)*g*x/quadratic f g x by ring,
      quadratic_log_slope_at_roots hg ef (add_neg_cancel a) ha hb]
    ring)
  have dE : HasDerivAt E (1/(x-a)) x := by
    have he' := (Real.hasDerivAt_log (sub_ne_zero.2 ha)).comp x ((hasDerivAt_id' x).sub_const a)
    simpa [E, Real.log_abs, Function.comp_def, one_div] using he'
  obtain ⟨dB,dG⟩ := folded_real_pole_pair (hasDerivAt_id' x) hsep ha hb
  simp only [Real.sqrt_sq_eq_abs]
  have d := (combine_coincident dl dE dB (dG.congr_deriv (by ring))).div_const h
  apply d.congr_deriv
  change L x*(1/(x-a))/h = L x/(e+h*x)
  rw [← ea]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]; ring

/-- The complex pole at a root, with the same square-root folds as written. -/
theorem rubiExtension03_04SimplePoleAtRoot_holds_complex
    (A b c f g p e h x : ℂ) (he : e ≠ 0) (hh : h ≠ 0)
    (hf : quadratic f g (-e/h) = 0)
    (ha : (x-(-e/h)).re ≠ 0) (hz : ((x-(-e/h))/(-(-e/h)-(-e/h))).re ≠ 1)
    (hD : PowerExtension.complex.powDefined (quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c 1 f g p x ∈ Complex.slitPlane) :
    let a := -e/h
    let L := logFactor PowerExtension.complex Complex.log A b c 1 f g p
    let Z := fun t => (t-a)/(-a-a)
    let S := fun t => ComplexFunctions.sqrt ((1-Z t)^2)
    let M := fun t => (1+Z t+S t)/2
    let B := fun t => Complex.log (1-Z t/(M t)^2)+Complex.log (M t)
    let G := fun t => -(1-Z t)/S t * Heads.complexPolyLog 2 (Z t/(M t)^2)+
      (Complex.log (M t))^2/2
    let E := fun t => Complex.log (ComplexFunctions.sqrt ((t-a)^2))
    HasDerivAt (fun t => ((L t-b*p*B t)*E t-b*p*(E t)^2/2+b*p*G t)/h) (L x/(e+h*x)) x := by
  dsimp only
  let a := -e/h
  let L := logFactor PowerExtension.complex Complex.log A b c 1 f g p
  obtain ⟨ef,ea⟩ := source_factor e h f g hh hf
  have hq : quadratic f g x ≠ 0 := PowerDerivativeLaws.complex.ne_zero _ _ hD
  have hfact (t : ℂ) : quadratic f g t = g*(t-a)*(t+a) := by rw [quadratic, ef]; ring
  have hg : g ≠ 0 := by intro hzero; apply hq; rw [hfact, hzero, zero_mul, zero_mul]
  have ha' : x ≠ a := by intro he; apply hq; rw [hfact, he, sub_self, mul_zero, zero_mul]
  have hb : x ≠ -a := by intro he; apply hq; rw [hfact, he, neg_add_cancel, mul_zero]
  have hsep : -a ≠ a := by
    have ha0 : a ≠ 0 := div_ne_zero (neg_ne_zero.2 he) hh
    intro heq; apply ha0
    apply (mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num))
    linear_combination -heq
  have dL := hasDerivAt_logFactor_complex (a := A) (b := b) (d := 1) (by simpa using hD) hW
  have dl : HasDerivAt L (b*p*(1/(x-a)+1/(x-(-a)))) x := dL.congr_deriv (by
    rw [show 2*b*p*g*x/quadratic f g x = 2*(b*p)*g*x/quadratic f g x by ring,
      quadratic_log_slope_at_roots hg ef (add_neg_cancel a) ha' hb]
    ring)
  have dE := complex_log_root_sq ((hasDerivAt_id' x).sub_const a) ha
  obtain ⟨dB,dG⟩ := folded_complex_pole_pair (hasDerivAt_id' x) hsep ha' hb hz
  have d := (combine_coincident dl dE dB (dG.congr_deriv (by ring))).div_const h
  apply d.congr_deriv
  change L x*(1/(x-a))/h = L x/(e+h*x)
  rw [← ea]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]; ring

end OSR.RubiExtension.Logarithms
