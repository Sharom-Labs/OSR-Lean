module

public import OSR.Heads.PolyLog
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialHyperbolicLog
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialMobiusLog

@[expose] public noncomputable section

/-! # Reflected exponential chart for a logarithm of coth -/

namespace OSR.RubiExtension.Logarithms

/-- The primitive on the reflected coth chart over ℝ. -/
theorem rubiExtension03_05CothLogExponentialReflectedBase_holds_real
    (a b c d x : ℝ) (hd : d ≠ 0)
    (hB : a+b ≠ 0)
    (hu : (a-b)*Real.exp (2*(-c)+2*(-d)*x)/(a+b) < 1)
    (hv : Real.exp (2*(-c)+2*(-d)*x) < 1) :
    let L := fun t => Real.log (a+b*OSR.RealFunctions.coth (c+d*t))
    let z := fun t => Real.exp (2*(-c)+2*(-d)*t)
    let u := fun t => (a-b)*z t/(a+b)
    let v := fun t => z t
    HasDerivAt (fun t => t*(L t-Real.log (1-u t)+Real.log (1-v t))-
      (Heads.realPolyLog 2 (u t)-Heads.realPolyLog 2 (v t))/(2*(-d))) (L x) x := by
  dsimp only
  have hL (t : ℝ) : a+(-b)*OSR.RealFunctions.coth (-c+(-d)*t) = a+b*OSR.RealFunctions.coth (c+d*t) := by
    rw [show -c+(-d)*t = -(c+d*t) by ring]
    simp only [OSR.RealFunctions.coth, Real.tanh_neg, one_div, inv_neg, neg_mul_neg]
  have hk : -d ≠ 0 := neg_ne_zero.mpr hd
  have h := rubiExtension03_05CothLogExponentialBase_holds_real a (-b) (-c) (-d)
    x hk (by simpa using hB)
    (by simpa only [sub_eq_add_neg, neg_neg] using hu) hv
  simpa only [hL, sub_eq_add_neg, neg_neg] using h

/-- The weighted reduction on the reflected coth chart over ℝ. -/
theorem rubiExtension03_05CothLogExponentialReflectedWeight_holds_real
    (a b c d e f x : ℝ) (m : ℕ) (hf : f ≠ 0) (N₁ N₂ : ℝ → ℝ)
    (hB : a+b ≠ 0)
    (hu : (a-b)*Real.exp (2*(-c)+2*(-d)*x)/(a+b) < 1)
    (hv : Real.exp (2*(-c)+2*(-d)*x) < 1) :
    let L := fun t => Real.log (a+b*OSR.RealFunctions.coth (c+d*t))
    let z := fun t => Real.exp (2*(-c)+2*(-d)*t)
    let u := fun t => (a-b)*z t/(a+b)
    let v := fun t => z t
    HasDerivAt N₁ ((e+f*x)^m*Real.log (1-u x)) x →
    HasDerivAt N₂ ((e+f*x)^m*Real.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℝ)+1)) *
      (L t-Real.log (1-u t)+Real.log (1-v t))+N₁ t-N₂ t) ((e+f*x)^m*L x) x := by
  dsimp only
  intro hN₁ hN₂
  have hL (t : ℝ) : a+(-b)*OSR.RealFunctions.coth (-c+(-d)*t) = a+b*OSR.RealFunctions.coth (c+d*t) := by
    rw [show -c+(-d)*t = -(c+d*t) by ring]
    simp only [OSR.RealFunctions.coth, Real.tanh_neg, one_div, inv_neg, neg_mul_neg]
  have h := rubiExtension03_05CothLogExponentialWeight_holds_real a (-b) (-c) (-d)
    e f x m hf N₁ N₂ (by simpa using hB)
    (by simpa only [sub_eq_add_neg, neg_neg] using hu) hv (by simpa only [sub_eq_add_neg, neg_neg] using hN₁) hN₂
  simpa only [hL, sub_eq_add_neg, neg_neg] using h

/-- The primitive on the reflected coth chart over ℂ. -/
theorem rubiExtension03_05CothLogExponentialReflectedBase_holds_complex
    (a b c d x : ℂ) (hd : d ≠ 0)
    (hB : a+b ≠ 0) (hp : Complex.sinh (c+d*x) ≠ 0)
    (hU : a+b*OSR.ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane)
    (hu : (a-b)*Complex.exp (2*(-c)+2*(-d)*x)/(a+b) ∈ Heads.polyLogPlane)
    (hv : Complex.exp (2*(-c)+2*(-d)*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*OSR.ComplexFunctions.coth (c+d*t))
    let z := fun t => Complex.exp (2*(-c)+2*(-d)*t)
    let u := fun t => (a-b)*z t/(a+b)
    let v := fun t => z t
    HasDerivAt (fun t => t*(L t-Complex.log (1-u t)+Complex.log (1-v t))-
      (Heads.complexPolyLog 2 (u t)-Heads.complexPolyLog 2 (v t))/(2*(-d))) (L x) x := by
  dsimp only
  have hL (t : ℂ) : a+(-b)*OSR.ComplexFunctions.coth (-c+(-d)*t) = a+b*OSR.ComplexFunctions.coth (c+d*t) := by
    rw [show -c+(-d)*t = -(c+d*t) by ring]
    simp only [OSR.ComplexFunctions.coth, Complex.cosh_neg, Complex.sinh_neg, div_neg, neg_mul_neg]
  have hk : -d ≠ 0 := neg_ne_zero.mpr hd
  have h := rubiExtension03_05CothLogExponentialBase_holds_complex a (-b) (-c) (-d)
    x hk (by simpa using hB)
    (by rwa [show -c+(-d)*x = -(c+d*x) by ring, Complex.sinh_neg, neg_ne_zero]) (by rw [hL]; exact hU)
    (by simpa only [sub_eq_add_neg, neg_neg] using hu) hv
  simpa only [hL, sub_eq_add_neg, neg_neg] using h

/-- The weighted reduction on the reflected coth chart over ℂ. -/
theorem rubiExtension03_05CothLogExponentialReflectedWeight_holds_complex
    (a b c d e f x : ℂ) (m : ℕ) (hf : f ≠ 0) (N₁ N₂ : ℂ → ℂ)
    (hB : a+b ≠ 0) (hp : Complex.sinh (c+d*x) ≠ 0)
    (hU : a+b*OSR.ComplexFunctions.coth (c+d*x) ∈ Complex.slitPlane)
    (hu : (a-b)*Complex.exp (2*(-c)+2*(-d)*x)/(a+b) ∈ Heads.polyLogPlane)
    (hv : Complex.exp (2*(-c)+2*(-d)*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*OSR.ComplexFunctions.coth (c+d*t))
    let z := fun t => Complex.exp (2*(-c)+2*(-d)*t)
    let u := fun t => (a-b)*z t/(a+b)
    let v := fun t => z t
    HasDerivAt N₁ ((e+f*x)^m*Complex.log (1-u x)) x →
    HasDerivAt N₂ ((e+f*x)^m*Complex.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℂ)+1)) *
      (L t-Complex.log (1-u t)+Complex.log (1-v t))+N₁ t-N₂ t) ((e+f*x)^m*L x) x := by
  dsimp only
  intro hN₁ hN₂
  have hL (t : ℂ) : a+(-b)*OSR.ComplexFunctions.coth (-c+(-d)*t) = a+b*OSR.ComplexFunctions.coth (c+d*t) := by
    rw [show -c+(-d)*t = -(c+d*t) by ring]
    simp only [OSR.ComplexFunctions.coth, Complex.cosh_neg, Complex.sinh_neg, div_neg, neg_mul_neg]
  have h := rubiExtension03_05CothLogExponentialWeight_holds_complex a (-b) (-c) (-d)
    e f x m hf N₁ N₂ (by simpa using hB)
    (by rwa [show -c+(-d)*x = -(c+d*x) by ring, Complex.sinh_neg, neg_ne_zero]) (by rw [hL]; exact hU)
    (by simpa only [sub_eq_add_neg, neg_neg] using hu) hv (by simpa only [sub_eq_add_neg, neg_neg] using hN₁) hN₂
  simpa only [hL, sub_eq_add_neg, neg_neg] using h

/-- If `a - b ≤ 0 < a + b`, the reflected chart covers every regular real point of the logarithm:
both logarithms of the result have a positive argument there.  This includes `a = 0` and `0 < b`. -/
theorem coth_log_reflected_chart_real (a b c d x : ℝ) (hB : a-b ≤ 0) (hA : 0 < a+b)
    (harg : c+d*x ≠ 0) (hU : 0 < a+b*OSR.RealFunctions.coth (c+d*x)) :
    Real.exp (2*(-c)+2*(-d)*x) < 1 ∧ (a-b)*Real.exp (2*(-c)+2*(-d)*x)/(a+b) < 1 := by
  have hz := Real.exp_pos (2*(-c)+2*(-d)*x)
  refine ⟨?_, (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hB hz.le) hA.le).trans_lt zero_lt_one⟩
  rw [Real.exp_lt_one_iff]
  by_contra! h
  have hn : c+d*x < 0 := lt_of_le_of_ne (by linarith only [h]) harg
  have ht : Real.tanh (c+d*x) < 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_neg_of_neg_of_pos (Real.sinh_neg_iff.2 hn) (Real.cosh_pos _)
  have hc : OSR.RealFunctions.coth (c+d*x) < -1 := by
    rw [OSR.RealFunctions.coth, one_div, ← neg_neg (Real.tanh (c+d*x)), inv_neg]
    exact neg_lt_neg ((one_lt_inv₀ (neg_pos.2 ht)).2 (neg_lt.1 (Real.neg_one_lt_tanh _)))
  have hb : 0 < b := by linarith only [hA, hB]
  have h' := mul_lt_mul_of_pos_left hc hb
  linarith only [hU, hB, h']

end OSR.RubiExtension.Logarithms
