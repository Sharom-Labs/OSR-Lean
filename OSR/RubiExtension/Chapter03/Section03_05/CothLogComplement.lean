module

public import OSR.Heads.PolyLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialLetterCoverage
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialLogKernel
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialPositiveLetter
import OSR.Toolkit.ArctanByParts

@[expose] public noncomputable section

/-! # Unweighted logarithms of an affine coth

The exponential denominator is a positive letter on both real intervals
of coth. A complementary dilogarithm integrates its logarithm on either
interval without changing the sign of the written slope. -/

namespace OSR.RubiExtension.Logarithms

open Filter Topology

private theorem coth_letter_eq {K : Type} [Field K] {a b z : K}
    (hB : a-b ≠ 0) (hz : 1-z ≠ 0) :
    a+b*((z+1)/(z-1)) = (a-b)*(1-(a+b)*z/(a-b))/(1-z) := by
  rw [show z-1 = -(1-z) by ring]
  field_simp [hB, hz]
  ring

private theorem coth_log_slopes {K : Type} [NontriviallyNormedField K]
    {ell T z : K → K} {a b k x : K}
    (hR : T = fun t => (z t+1)/(z t-1)) (hB : a-b ≠ 0)
    (dz : HasDerivAt z (k*z x) x) (hz : 1-z x ≠ 0)
    (hu : 1-(a+b)*z x/(a-b) ≠ 0)
    (hℓ : HasDerivAt ell (a+b*T x)⁻¹ (a+b*T x)) :
    let u := fun t => (a+b)*z t/(a-b)
    HasDerivAt (fun t => ell (a+b*T t)) (-k*u x/(1-u x) - -k*z x/(1-z x)) x := by
  dsimp only
  let u := fun t => (a+b)*z t/(a-b)
  let U := fun t => (a-b)*(1-u t)/(1-z t)
  have du : HasDerivAt u (k*u x) x := ((dz.const_mul (a+b)).div_const (a-b)).congr_deriv (by
    dsimp [u]; ring)
  have eqU : (fun t => a+b*T t) =ᶠ[𝓝 x] U := by
    filter_upwards [(dz.continuousAt.const_sub 1).eventually_ne hz] with t ht
    change a+b*T t = U t
    rw [hR]
    exact coth_letter_eq hB ht
  have dU := ((du.const_sub 1).const_mul (a-b)).div (dz.const_sub 1) hz
  have hE : HasDerivAt ell (U x)⁻¹ (U x) := eqU.self_of_nhds ▸ hℓ
  have dL := hE.comp x dU
  have h : HasDerivAt (ell ∘ U) (-k*u x/(1-u x) - -k*z x/(1-z x)) x := by
    apply dL.congr_deriv
    change ((a-b)*(1-u x)/(1-z x))⁻¹ * _ = _
    have hu' : 1-u x ≠ 0 := hu
    field_simp [hB, hu', hz] <;> ring
  apply h.congr_of_eventuallyEq
  exact eqU.mono (fun t ht => by
    change a+b*T t = U t at ht
    change ell (a+b*T t) = ell (U t)
    rw [ht])

private theorem combine_coth_letters {K : Type} [NontriviallyNormedField K]
    {L B₁ B₂ D₁ D₂ : K → K} {x s₁ s₂ : K}
    (dL : HasDerivAt L (s₁-s₂) x) (dB₁ : HasDerivAt B₁ s₁ x) (dB₂ : HasDerivAt B₂ s₂ x)
    (dD₁ : HasDerivAt D₁ (B₁ x) x) (dD₂ : HasDerivAt D₂ (B₂ x) x) :
    HasDerivAt (fun t => t*(L t-B₁ t+B₂ t)+D₁ t-D₂ t) (L x) x := by
  have d := (dL.sub dB₁).add dB₂
  apply ((((hasDerivAt_id' x).mul d).add dD₁).sub dD₂).congr_deriv
  simp only [id_eq, Pi.add_apply, Pi.sub_apply]
  ring

private theorem coth_complex_ratio (c d : ℂ) :
    (fun t => OSR.ComplexFunctions.coth (c+d*t)) =
      (fun t => (Complex.exp (2*c+2*d*t)+1)/(Complex.exp (2*c+2*d*t)-1)) := by
  funext t
  rw [show 2*c+2*d*t = 2*(c+d*t) by ring]
  simpa [div_eq_mul_inv, sub_eq_add_neg] using (OSR.Toolkit.coth_eq_exp_ratio (c+d*t)).1

private theorem coth_real_ratio (c d : ℝ) :
    (fun t => OSR.RealFunctions.coth (c+d*t)) =
      (fun t => (Real.exp (2*c+2*d*t)+1)/(Real.exp (2*c+2*d*t)-1)) := by
  funext t
  rw [OSR.RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, one_div, inv_div, Real.cosh_eq, Real.sinh_eq,
    div_div_div_cancel_right₀ two_ne_zero, ← div_div_div_cancel_right₀ (Real.exp_ne_zero (-(c+d*t)))]
  simp only [add_div, sub_div, ← Real.exp_sub, sub_neg_eq_add, sub_self, Real.exp_zero]
  rw [show c+d*t+(c+d*t) = 2*c+2*d*t by ring]

private theorem coth_complement_complex {c d x : ℂ} (a b : ℂ)
    (hz : 1-Complex.exp (2*c+2*d*x) ≠ 0) (hB : a-b ≠ 0)
    (hu : 1-(a+b)*Complex.exp (2*c+2*d*x)/(a-b) ≠ 0)
    (hU : a+b*OSR.ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane)
    {B₁ B₂ D₁ D₂ : ℂ → ℂ}
    (dB₁ : HasDerivAt B₁ (-(2*d)*((a+b)*Complex.exp (2*c+2*d*x)/(a-b))/(1-(a+b)*Complex.exp (2*c+2*d*x)/(a-b))) x)
    (dB₂ : HasDerivAt B₂ (-(2*d)*Complex.exp (2*c+2*d*x)/(1-Complex.exp (2*c+2*d*x))) x)
    (dD₁ : HasDerivAt D₁ (B₁ x) x) (dD₂ : HasDerivAt D₂ (B₂ x) x) :
    let L := fun t => Complex.log (a+b*OSR.ComplexFunctions.coth (c+d*t))
    HasDerivAt (fun t => t*(L t-B₁ t+B₂ t)+D₁ t-D₂ t) (L x) x := by
  have dz : HasDerivAt (fun t => Complex.exp (2*c+2*d*t)) (2*d*Complex.exp (2*c+2*d*x)) x := by
    exact (((hasDerivAt_id' x).const_mul (2*d)).const_add (2*c)).cexp.congr_deriv (by ring)
  exact combine_coth_letters (coth_log_slopes (coth_complex_ratio c d) hB dz hz hu
    (Complex.hasDerivAt_log hU)) dB₁ dB₂ dD₁ dD₂

private theorem coth_complement_real {c d x : ℝ} (a b : ℝ)
    (hz : 1-Real.exp (2*c+2*d*x) ≠ 0) (hB : a-b ≠ 0)
    (hu : 1-(a+b)*Real.exp (2*c+2*d*x)/(a-b) ≠ 0)
    {B₁ B₂ D₁ D₂ : ℝ → ℝ}
    (dB₁ : HasDerivAt B₁ (-(2*d)*((a+b)*Real.exp (2*c+2*d*x)/(a-b))/(1-(a+b)*Real.exp (2*c+2*d*x)/(a-b))) x)
    (dB₂ : HasDerivAt B₂ (-(2*d)*Real.exp (2*c+2*d*x)/(1-Real.exp (2*c+2*d*x))) x)
    (dD₁ : HasDerivAt D₁ (B₁ x) x) (dD₂ : HasDerivAt D₂ (B₂ x) x) :
    let L := fun t => Real.log (a+b*OSR.RealFunctions.coth (c+d*t))
    HasDerivAt (fun t => t*(L t-B₁ t+B₂ t)+D₁ t-D₂ t) (L x) x := by
  have dz : HasDerivAt (fun t => Real.exp (2*c+2*d*t)) (2*d*Real.exp (2*c+2*d*x)) x := by
    exact (((hasDerivAt_id' x).const_mul (2*d)).const_add (2*c)).exp.congr_deriv (by ring)
  have hU : a+b*OSR.RealFunctions.coth (c+d*x) ≠ 0 := by
    rw [congrFun (coth_real_ratio c d) x, coth_letter_eq hB hz]
    exact div_ne_zero (mul_ne_zero hB hu) hz
  exact combine_coth_letters (coth_log_slopes (coth_real_ratio c d) hB dz hz hu
    (Real.hasDerivAt_log hU)) dB₁ dB₂ dD₁ dD₂

/-- The coth primitive using a complementary denominator over ℝ. -/
theorem rubiExtension03_05CothLogComplementDenominator_holds_real (a b c d x : ℝ)
    (hd : d ≠ 0) (hB : a-b ≠ 0) (hz : 1-Real.exp (2*c+2*d*x) ≠ 0)
    (hu : (a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1) :
    let L := fun t => Real.log (a+b*OSR.RealFunctions.coth (c+d*t))
    let z := fun t => Real.exp (2*c+2*d*t)
    let u := fun t => (a+b)*z t/(a-b)
    let Bv := fun t => Real.log ((1-z t)^2)/2
    let Dv := fun t => (Heads.realPolyLog 2 (1-z t)+Real.log (z t)*Bv t)/(2*d)
    let Bu := fun t => Real.log (1-u t)
    let Du := fun t => -Heads.realPolyLog 2 (u t)/(2*d)
    HasDerivAt (fun t => t*(L t-Bu t+Bv t)+Du t-Dv t) (L x) x := by
  dsimp only
  let z := fun t => Real.exp (2*c+2*d*t)
  let u := fun t => (a+b)*z t/(a-b)
  have hk : 2*d ≠ 0 := mul_ne_zero two_ne_zero hd
  have dz : HasDerivAt z (2*d*z x) x := by
    exact (((hasDerivAt_id' x).const_mul (2*d)).const_add (2*c)).exp.congr_deriv (by dsimp [z]; ring)
  have du : HasDerivAt u (2*d*u x) x := ((dz.const_mul (a+b)).div_const (a-b)).congr_deriv (by dsimp [u]; ring)
  have ⟨dBv,dDv⟩ := positive_letter_kernel_real hk dz (Real.exp_pos _) hz
  have h₁ := (sub_pos.2 hu).ne'
  have dh := Real.hasDerivAt_log h₁
  have dBu := (dh.comp x (du.const_sub 1)).congr_deriv
    (show _ = -(2*d)*u x/(1-u x) by ring)
  have dDu : HasDerivAt (fun t => -Heads.realPolyLog 2 (u t)/(2*d)) (Real.log (1-u x)) x := by
    by_cases hAB : a+b = 0
    · simpa [u, hAB, Heads.realPolyLog_zero_right] using (hasDerivAt_const x (0 : ℝ))
    · have hn : u x ≠ 0 := div_ne_zero (mul_ne_zero hAB (Real.exp_ne_zero _)) hB
      have h := (derivative_real_exp_dilog du hu hn).div_const (2*d)
      exact h.congr_deriv (by field_simp [hk])
  exact coth_complement_real a b hz hB h₁ dBu dBv dDu dDv

/-- The coth primitive using a complementary denominator and numerator over ℝ. -/
theorem rubiExtension03_05CothLogComplementBoth_holds_real (a b c d x : ℝ)
    (hd : d ≠ 0) (hB : a-b ≠ 0) (hz : 1-Real.exp (2*c+2*d*x) ≠ 0)
    (hu : 0 < (a+b)*Real.exp (2*c+2*d*x)/(a-b)) (hu₁ : 1-(a+b)*Real.exp (2*c+2*d*x)/(a-b) ≠ 0) :
    let L := fun t => Real.log (a+b*OSR.RealFunctions.coth (c+d*t))
    let z := fun t => Real.exp (2*c+2*d*t)
    let u := fun t => (a+b)*z t/(a-b)
    let Bv := fun t => Real.log ((1-z t)^2)/2
    let Dv := fun t => (Heads.realPolyLog 2 (1-z t)+Real.log (z t)*Bv t)/(2*d)
    let Bu := fun t => Real.log ((1-u t)^2)/2
    let Du := fun t => (Heads.realPolyLog 2 (1-u t)+Real.log (u t)*Bu t)/(2*d)
    HasDerivAt (fun t => t*(L t-Bu t+Bv t)+Du t-Dv t) (L x) x := by
  dsimp only
  let z := fun t => Real.exp (2*c+2*d*t)
  let u := fun t => (a+b)*z t/(a-b)
  have hk : 2*d ≠ 0 := mul_ne_zero two_ne_zero hd
  have dz : HasDerivAt z (2*d*z x) x := by
    exact (((hasDerivAt_id' x).const_mul (2*d)).const_add (2*c)).exp.congr_deriv (by dsimp [z]; ring)
  have du : HasDerivAt u (2*d*u x) x := ((dz.const_mul (a+b)).div_const (a-b)).congr_deriv (by dsimp [u]; ring)
  have ⟨dBv,dDv⟩ := positive_letter_kernel_real hk dz (Real.exp_pos _) hz
  have ⟨dBu,dDu⟩ := positive_letter_kernel_real hk du hu hu₁
  exact coth_complement_real a b hz hB hu₁ dBu dBv dDu dDv

/-- The coth primitive using a complementary denominator over ℂ. -/
theorem rubiExtension03_05CothLogComplementDenominator_holds_complex (a b c d x : ℂ)
    (hd : d ≠ 0) (hB : a-b ≠ 0) (hz : (1-Complex.exp (2*c+2*d*x))^2 ∈ Complex.slitPlane)
    (hv : Complex.exp (2*c+2*d*x) ∈ Complex.slitPlane)
    (hU : a+b*OSR.ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane)
    (hu : (a+b)*Complex.exp (2*c+2*d*x)/(a-b) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*OSR.ComplexFunctions.coth (c+d*t))
    let z := fun t => Complex.exp (2*c+2*d*t)
    let u := fun t => (a+b)*z t/(a-b)
    let Bv := fun t => Complex.log ((1-z t)^2)/2
    let Dv := fun t => (Heads.complexPolyLog 2 (1-z t)+Complex.log (z t)*Bv t)/(2*d)
    let Bu := fun t => Complex.log (1-u t)
    let Du := fun t => -Heads.complexPolyLog 2 (u t)/(2*d)
    HasDerivAt (fun t => t*(L t-Bu t+Bv t)+Du t-Dv t) (L x) x := by
  dsimp only
  let z := fun t => Complex.exp (2*c+2*d*t)
  let u := fun t => (a+b)*z t/(a-b)
  have hk : 2*d ≠ 0 := mul_ne_zero two_ne_zero hd
  have dz : HasDerivAt z (2*d*z x) x := by
    exact (((hasDerivAt_id' x).const_mul (2*d)).const_add (2*c)).cexp.congr_deriv (by dsimp [z]; ring)
  have du : HasDerivAt u (2*d*u x) x := ((dz.const_mul (a+b)).div_const (a-b)).congr_deriv (by dsimp [u]; ring)
  have ⟨dBv,dDv⟩ := positive_letter_kernel_complex hk dz hv hz
  have hb : 1-u x ∈ Complex.slitPlane := by
    rcases hu with h | h
    · exact .inr (by simpa using h)
    · exact .inl (by simpa using sub_pos.2 h)
  have h₁ := Complex.slitPlane_ne_zero hb
  have dh := Complex.hasDerivAt_log hb
  have dBu := (dh.comp x (du.const_sub 1)).congr_deriv
    (show _ = -(2*d)*u x/(1-u x) by ring)
  have dDu : HasDerivAt (fun t => -Heads.complexPolyLog 2 (u t)/(2*d)) (Complex.log (1-u x)) x := by
    by_cases hAB : a+b = 0
    · simpa [u, hAB, Heads.complexPolyLog_zero_right] using (hasDerivAt_const x (0 : ℂ))
    · have hn : u x ≠ 0 := div_ne_zero (mul_ne_zero hAB (Complex.exp_ne_zero _)) hB
      have h := (derivative_complex_exp_dilog du hu hn).div_const (2*d)
      exact h.congr_deriv (by field_simp [hk])
  exact coth_complement_complex a b (fun h => Complex.slitPlane_ne_zero hz (by simp [h])) hB h₁ hU dBu dBv dDu dDv

/-- The coth primitive using a complementary denominator and numerator over ℂ. -/
theorem rubiExtension03_05CothLogComplementBoth_holds_complex (a b c d x : ℂ)
    (hd : d ≠ 0) (hB : a-b ≠ 0) (hz : (1-Complex.exp (2*c+2*d*x))^2 ∈ Complex.slitPlane)
    (hv : Complex.exp (2*c+2*d*x) ∈ Complex.slitPlane)
    (hU : a+b*OSR.ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane)
    (hu : (a+b)*Complex.exp (2*c+2*d*x)/(a-b) ∈ Complex.slitPlane)
    (hu₁ : (1-(a+b)*Complex.exp (2*c+2*d*x)/(a-b))^2 ∈ Complex.slitPlane) :
    let L := fun t => Complex.log (a+b*OSR.ComplexFunctions.coth (c+d*t))
    let z := fun t => Complex.exp (2*c+2*d*t)
    let u := fun t => (a+b)*z t/(a-b)
    let Bv := fun t => Complex.log ((1-z t)^2)/2
    let Dv := fun t => (Heads.complexPolyLog 2 (1-z t)+Complex.log (z t)*Bv t)/(2*d)
    let Bu := fun t => Complex.log ((1-u t)^2)/2
    let Du := fun t => (Heads.complexPolyLog 2 (1-u t)+Complex.log (u t)*Bu t)/(2*d)
    HasDerivAt (fun t => t*(L t-Bu t+Bv t)+Du t-Dv t) (L x) x := by
  dsimp only
  let z := fun t => Complex.exp (2*c+2*d*t)
  let u := fun t => (a+b)*z t/(a-b)
  have hk : 2*d ≠ 0 := mul_ne_zero two_ne_zero hd
  have dz : HasDerivAt z (2*d*z x) x := by
    exact (((hasDerivAt_id' x).const_mul (2*d)).const_add (2*c)).cexp.congr_deriv (by dsimp [z]; ring)
  have du : HasDerivAt u (2*d*u x) x := ((dz.const_mul (a+b)).div_const (a-b)).congr_deriv (by dsimp [u]; ring)
  have ⟨dBv,dDv⟩ := positive_letter_kernel_complex hk dz hv hz
  have ⟨dBu,dDu⟩ := positive_letter_kernel_complex hk du hu hu₁
  exact coth_complement_complex a b (fun h => Complex.slitPlane_ne_zero hz (by simp [h])) hB (fun h => Complex.slitPlane_ne_zero hu₁ (by simp [h])) hU dBu dBv dDu dDv

/-- At zero constant numerator coefficient, reflection leaves only the
complementary denominator letter, over ℝ. -/
theorem rubiExtension03_05CothLogMonomialNumerator_holds_real (a b c d x : ℝ)
    (hd : d ≠ 0) (h₀ : a = b) (hA : a+b ≠ 0) (hv : 1-Real.exp (2*(-c)+2*(-d)*x) ≠ 0) :
    let L := fun t => Real.log (a+b*OSR.RealFunctions.coth (c+d*t))
    let v := fun t => Real.exp (2*(-c)+2*(-d)*t)
    let B := fun t => Real.log ((1-v t)^2)/2
    HasDerivAt (fun t => t*(L t+B t)-
      (Heads.realPolyLog 2 (1-v t)+Real.log (v t)*B t)/(2*(-d))) (L x) x := by
  subst b
  dsimp only
  have hL (t : ℝ) : a+(-a)*OSR.RealFunctions.coth (-c+(-d)*t) = a+a*OSR.RealFunctions.coth (c+d*t) := by
    rw [show -c+(-d)*t = -(c+d*t) by ring]
    simp only [OSR.RealFunctions.coth, Real.tanh_neg, one_div, inv_neg, neg_mul_neg]
  have h := rubiExtension03_05CothLogComplementDenominator_holds_real a (-a) (-c) (-d) x
    (neg_ne_zero.mpr hd) (by simpa using hA) hv
    (by simp)
  simpa only [hL, add_neg_cancel, sub_neg_eq_add, zero_mul, neg_zero, zero_div, sub_zero,
    Heads.realPolyLog_zero_right, Real.log_one, add_zero, zero_add] using h

/-- At zero constant numerator coefficient, reflection leaves only the
complementary denominator letter, over ℂ. -/
theorem rubiExtension03_05CothLogMonomialNumerator_holds_complex (a b c d x : ℂ)
    (hd : d ≠ 0) (h₀ : a = b) (hA : a+b ≠ 0) (hv : (1-Complex.exp (2*(-c)+2*(-d)*x))^2 ∈ Complex.slitPlane)
    (hv₀ : Complex.exp (2*(-c)+2*(-d)*x) ∈ Complex.slitPlane)
    (hU : a+b*OSR.ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane) :
    let L := fun t => Complex.log (a+b*OSR.ComplexFunctions.coth (c+d*t))
    let v := fun t => Complex.exp (2*(-c)+2*(-d)*t)
    let B := fun t => Complex.log ((1-v t)^2)/2
    HasDerivAt (fun t => t*(L t+B t)-
      (Heads.complexPolyLog 2 (1-v t)+Complex.log (v t)*B t)/(2*(-d))) (L x) x := by
  subst b
  dsimp only
  have hL (t : ℂ) : a+(-a)*OSR.ComplexFunctions.coth (-c+(-d)*t) = a+a*OSR.ComplexFunctions.coth (c+d*t) := by
    rw [show -c+(-d)*t = -(c+d*t) by ring]
    simp only [OSR.ComplexFunctions.coth, Complex.cosh_neg, Complex.sinh_neg, div_neg, neg_mul_neg]
  have h := rubiExtension03_05CothLogComplementDenominator_holds_complex a (-a) (-c) (-d) x
    (neg_ne_zero.mpr hd) (by simpa using hA) hv
    hv₀ (by rwa [hL])
    (by exact Or.inr (by simp))
  simpa only [hL, add_neg_cancel, sub_neg_eq_add, zero_mul, neg_zero, zero_div, sub_zero,
    Heads.complexPolyLog_zero_right, Complex.log_one, add_zero, zero_add] using h

/-- The three real coth complement selectors cover every regular real
unweighted source at a nonzero slope. -/
theorem coth_log_complement_chart_real (a b c d x : ℝ) (harg : c+d*x ≠ 0)
    (hU : 0 < a+b*OSR.RealFunctions.coth (c+d*x)) :
    let z := Real.exp (2*c+2*d*x)
    let u := (a+b)*z/(a-b)
    (a = b ∧ a+b ≠ 0 ∧ 1-Real.exp (2*(-c)+2*(-d)*x) ≠ 0) ∨
    (a-b ≠ 0 ∧ 1-z ≠ 0 ∧
      ((0 < (a+b)/(a-b) ∧ 0 < u ∧ 1-u ≠ 0) ∨ ((a+b)/(a-b) ≤ 0 ∧ u < 1))) := by
  dsimp only
  let z := Real.exp (2*c+2*d*x)
  have hz : 1-z ≠ 0 := by
    intro h
    have h' : Real.exp (2*c+2*d*x) = 1 := (sub_eq_zero.mp h).symm
    apply harg
    have h₀ := Real.exp_injective (h'.trans Real.exp_zero.symm)
    linarith only [h₀]
  by_cases hab : a = b
  · refine .inl ⟨hab, ?_, ?_⟩
    · intro h
      have ha : a = 0 := by linarith only [hab,h]
      subst b
      subst a
      simp at hU
    · intro h
      have h' : Real.exp (2*(-c)+2*(-d)*x) = 1 := (sub_eq_zero.mp h).symm
      apply harg
      have h₀ := Real.exp_injective (h'.trans Real.exp_zero.symm)
      linarith only [h₀]
  · have hB := sub_ne_zero.mpr hab
    refine .inr ⟨hB, hz, ?_⟩
    have hu : 1-(a+b)*z/(a-b) ≠ 0 := by
      intro h
      have he := congrFun (coth_real_ratio c d) x
      change OSR.RealFunctions.coth (c+d*x) = (z+1)/(z-1) at he
      rw [he, coth_letter_eq hB hz, h, mul_zero, zero_div] at hU
      exact (lt_irrefl _ hU)
    rw [show (a+b)*z/(a-b) = ((a+b)/(a-b))*z by ring] at hu ⊢
    rcases lt_or_ge 0 ((a+b)/(a-b)) with hp | hn
    · exact .inl ⟨hp, mul_pos hp (Real.exp_pos _), hu⟩
    · exact .inr ⟨hn, (mul_nonpos_of_nonpos_of_nonneg hn (Real.exp_pos _).le).trans_lt zero_lt_one⟩

private theorem weighted_coth_nonzero_constant_real (a b c d e f x : ℝ) (m : ℕ)
    (hd : d ≠ 0) (hf : f ≠ 0) (hB : a-b ≠ 0) (hz : 1-Real.exp (2*c+2*d*x) ≠ 0)
    (hU : 0 < a+b*OSR.RealFunctions.coth (c+d*x)) :
    ∃ F : ℝ → ℝ, HasDerivAt F ((e+f*x)^m*Real.log (a+b*OSR.RealFunctions.coth (c+d*x))) x := by
  let z := fun t => Real.exp (2*c+2*d*t)
  let u := fun t => (a+b)*z t/(a-b)
  have hz₀ (t : ℝ) : z t ≠ 0 := Real.exp_ne_zero _
  have hu₀ : u = 0 ∨ u x ≠ 0 := by
    by_cases ha : a+b = 0
    · left; funext t; simp [u, ha]
    · exact .inr (div_ne_zero (mul_ne_zero ha (hz₀ x)) hB)
  have hu : 1-u x ≠ 0 := by
    intro h
    have he := congrFun (coth_real_ratio c d) x
    change OSR.RealFunctions.coth (c+d*x) = (z x+1)/(z x-1) at he
    rw [he, coth_letter_eq hB hz, show (a+b)*z x/(a-b) = u x from rfl,
      h, mul_zero, zero_div] at hU
    exact (lt_irrefl _ hU)
  have dz : HasDerivAt z (2*d*z x) x :=
    (((hasDerivAt_id' x).const_mul (2*d)).const_add (2*c)).exp.congr_deriv (by dsimp [z]; ring)
  have du : HasDerivAt u (2*d*u x) x :=
    ((dz.const_mul (a+b)).div_const (a-b)).congr_deriv (by dsimp [u]; ring)
  have dL := coth_log_slopes (coth_real_ratio c d) hB dz hz hu (Real.hasDerivAt_log hU.ne')
  apply weighted_exponential_log_cover_real (μ := 0) hf (mul_ne_zero two_ne_zero hd) m du dz
    (fun h => hu (by rw [h, sub_self])) (fun h => hz (sub_eq_zero.mpr h.symm)) hu₀ (.inr (hz₀ x))
  simpa only [zero_add] using dL

/-- A weighted coth log has a local primitive at every regular source point.
This is a chart-coverage theorem, not a selector for the written rules. -/
theorem weighted_coth_log_cover_real (a b c d e f x : ℝ) (m : ℕ)
    (hd : d ≠ 0) (hf : f ≠ 0) (hz : 1-Real.exp (2*c+2*d*x) ≠ 0)
    (hU : 0 < a+b*OSR.RealFunctions.coth (c+d*x)) :
    ∃ F : ℝ → ℝ, HasDerivAt F ((e+f*x)^m*Real.log (a+b*OSR.RealFunctions.coth (c+d*x))) x := by
  by_cases hab : a = b
  · subst b
    have hA : a-(-a) ≠ 0 := by
      intro he
      have ha : a = 0 := by linear_combination he / 2
      simp [ha] at hU
    have eqpow : Real.exp (2*(-c)+2*(-d)*x) = (Real.exp (2*c+2*d*x))⁻¹ := by
      rw [show 2*(-c)+2*(-d)*x = -(2*c+2*d*x) by ring, Real.exp_neg]
    have hv : 1-Real.exp (2*(-c)+2*(-d)*x) ≠ 0 := by
      rw [eqpow, sub_ne_zero]
      intro h
      have h' := congrArg (fun z : ℝ => z⁻¹) h
      apply hz
      simpa only [inv_inv, inv_one, sub_eq_zero] using h'
    have hL (t : ℝ) : a+(-a)*OSR.RealFunctions.coth (-c+(-d)*t) = a+a*OSR.RealFunctions.coth (c+d*t) := by
      rw [show -c+(-d)*t = -(c+d*t) by ring]
      simp only [OSR.RealFunctions.coth, Real.tanh_neg, one_div, inv_neg, neg_mul_neg]
    exact (weighted_coth_nonzero_constant_real a (-a) (-c) (-d) e f x m
      (neg_ne_zero.mpr hd) hf hA hv (by rwa [hL])).imp (fun F hF => by rwa [hL] at hF)
  · exact weighted_coth_nonzero_constant_real a b c d e f x m hd hf
      (sub_ne_zero.mpr hab) hz hU

private theorem weighted_coth_nonzero_constant_complex (a b c d e f x : ℂ) (m : ℕ)
    (hd : d ≠ 0) (hf : f ≠ 0) (hB : a-b ≠ 0) (hz : 1-Complex.exp (2*c+2*d*x) ≠ 0)
    (hU : a+b*OSR.ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, HasDerivAt F ((e+f*x)^m*Complex.log (a+b*OSR.ComplexFunctions.coth (c+d*x))) x := by
  let z := fun t => Complex.exp (2*c+2*d*t)
  let u := fun t => (a+b)*z t/(a-b)
  have hz₀ (t : ℂ) : z t ≠ 0 := Complex.exp_ne_zero _
  have hu₀ : u = 0 ∨ u x ≠ 0 := by
    by_cases ha : a+b = 0
    · left; funext t; simp [u, ha]
    · exact .inr (div_ne_zero (mul_ne_zero ha (hz₀ x)) hB)
  have hu : 1-u x ≠ 0 := by
    intro h
    have he := congrFun (coth_complex_ratio c d) x
    change OSR.ComplexFunctions.coth (c+d*x) = (z x+1)/(z x-1) at he
    rw [he, coth_letter_eq hB hz, show (a+b)*z x/(a-b) = u x from rfl,
      h, mul_zero, zero_div] at hU
    exact Complex.slitPlane_ne_zero hU rfl
  have dz : HasDerivAt z (2*d*z x) x :=
    (((hasDerivAt_id' x).const_mul (2*d)).const_add (2*c)).cexp.congr_deriv (by dsimp [z]; ring)
  have du : HasDerivAt u (2*d*u x) x :=
    ((dz.const_mul (a+b)).div_const (a-b)).congr_deriv (by dsimp [u]; ring)
  have dL := coth_log_slopes (coth_complex_ratio c d) hB dz hz hu (Complex.hasDerivAt_log hU)
  apply weighted_exponential_log_cover_complex (μ := 0) hf (mul_ne_zero two_ne_zero hd) m du dz
    (fun h => hu (by rw [h, sub_self])) (fun h => hz (sub_eq_zero.mpr h.symm)) hu₀ (.inr (hz₀ x))
  simpa only [zero_add] using dL

/-- A weighted coth log has a local primitive at every regular source point.
This is a chart-coverage theorem, not a selector for the written rules. -/
theorem weighted_coth_log_cover_complex (a b c d e f x : ℂ) (m : ℕ)
    (hd : d ≠ 0) (hf : f ≠ 0) (hz : 1-Complex.exp (2*c+2*d*x) ≠ 0)
    (hU : a+b*OSR.ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, HasDerivAt F ((e+f*x)^m*Complex.log (a+b*OSR.ComplexFunctions.coth (c+d*x))) x := by
  by_cases hab : a = b
  · subst b
    have hA : a-(-a) ≠ 0 := by
      intro he
      have ha : a = 0 := by linear_combination he / 2
      simp [ha] at hU
    have eqpow : Complex.exp (2*(-c)+2*(-d)*x) = (Complex.exp (2*c+2*d*x))⁻¹ := by
      rw [show 2*(-c)+2*(-d)*x = -(2*c+2*d*x) by ring, Complex.exp_neg]
    have hv : 1-Complex.exp (2*(-c)+2*(-d)*x) ≠ 0 := by
      rw [eqpow, sub_ne_zero]
      intro h
      have h' := congrArg (fun z : ℂ => z⁻¹) h
      apply hz
      simpa only [inv_inv, inv_one, sub_eq_zero] using h'
    have hL (t : ℂ) : a+(-a)*OSR.ComplexFunctions.coth (-c+(-d)*t) = a+a*OSR.ComplexFunctions.coth (c+d*t) := by
      rw [show -c+(-d)*t = -(c+d*t) by ring]
      simp only [OSR.ComplexFunctions.coth, Complex.cosh_neg, Complex.sinh_neg, div_neg, neg_mul_neg]
    exact (weighted_coth_nonzero_constant_complex a (-a) (-c) (-d) e f x m
      (neg_ne_zero.mpr hd) hf hA hv (by rwa [hL])).imp (fun F hF => by rwa [hL] at hF)
  · exact weighted_coth_nonzero_constant_complex a b c d e f x m hd hf
      (sub_ne_zero.mpr hab) hz hU

end OSR.RubiExtension.Logarithms
