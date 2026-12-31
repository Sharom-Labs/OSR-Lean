module

public import OSR.Heads.PolyLog
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialHyperbolicLog
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialMobiusLog

@[expose] public noncomputable section

/-! # Reflected exponential chart for a hyperbolic logarithm -/

namespace OSR.RubiExtension.Logarithms

/-- The primitive on the reflected tanh chart over ℝ. -/
theorem rubiExtension03_05TanhLogExponentialReflectedBase_holds_real
    (a b c d x : ℝ) (hd : d ≠ 0)
    (hB : a+b ≠ 0)
    (hu : -(a-b)*Real.exp (2*(-c)+2*(-d)*x)/(a+b) < 1)
    (hv : -Real.exp (2*(-c)+2*(-d)*x) < 1) :
    let L := fun t => Real.log (a+b*Real.tanh (c+d*t))
    let z := fun t => Real.exp (2*(-c)+2*(-d)*t)
    let u := fun t => -(a-b)*z t/(a+b)
    let v := fun t => -z t
    HasDerivAt (fun t => t*(L t-Real.log (1-u t)+Real.log (1-v t))-
      (Heads.realPolyLog 2 (u t)-Heads.realPolyLog 2 (v t))/(2*(-d))) (L x) x := by
  dsimp only
  have hL (t : ℝ) : a+(-b)*Real.tanh (-c+(-d)*t) = a+b*Real.tanh (c+d*t) := by
    rw [show -c+(-d)*t = -(c+d*t) by ring, Real.tanh_neg, neg_mul_neg]
  have hk : -d ≠ 0 := neg_ne_zero.mpr hd
  have h := rubiExtension03_05TanhLogExponentialBase_holds_real a (-b) (-c) (-d)
    x hk (by simpa using hB)
    (by simpa only [sub_eq_add_neg, neg_neg] using hu) hv
  simpa only [hL, sub_eq_add_neg, neg_neg] using h

/-- The weighted reduction on the reflected tanh chart over ℝ. -/
theorem rubiExtension03_05TanhLogExponentialReflectedWeight_holds_real
    (a b c d e f x : ℝ) (m : ℕ) (hf : f ≠ 0) (N₁ N₂ : ℝ → ℝ)
    (hB : a+b ≠ 0)
    (hu : -(a-b)*Real.exp (2*(-c)+2*(-d)*x)/(a+b) < 1)
    (hv : -Real.exp (2*(-c)+2*(-d)*x) < 1) :
    let L := fun t => Real.log (a+b*Real.tanh (c+d*t))
    let z := fun t => Real.exp (2*(-c)+2*(-d)*t)
    let u := fun t => -(a-b)*z t/(a+b)
    let v := fun t => -z t
    HasDerivAt N₁ ((e+f*x)^m*Real.log (1-u x)) x →
    HasDerivAt N₂ ((e+f*x)^m*Real.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℝ)+1)) *
      (L t-Real.log (1-u t)+Real.log (1-v t))+N₁ t-N₂ t) ((e+f*x)^m*L x) x := by
  dsimp only
  intro hN₁ hN₂
  have hL (t : ℝ) : a+(-b)*Real.tanh (-c+(-d)*t) = a+b*Real.tanh (c+d*t) := by
    rw [show -c+(-d)*t = -(c+d*t) by ring, Real.tanh_neg, neg_mul_neg]
  have h := rubiExtension03_05TanhLogExponentialWeight_holds_real a (-b) (-c) (-d)
    e f x m hf N₁ N₂ (by simpa using hB)
    (by simpa only [sub_eq_add_neg, neg_neg] using hu) hv (by simpa only [sub_eq_add_neg, neg_neg] using hN₁) hN₂
  simpa only [hL, sub_eq_add_neg, neg_neg] using h

/-- The primitive on the reflected tanh chart over ℂ. -/
theorem rubiExtension03_05TanhLogExponentialReflectedBase_holds_complex
    (a b c d x : ℂ) (hd : d ≠ 0)
    (hB : a+b ≠ 0) (hp : Complex.cosh (c+d*x) ≠ 0)
    (hU : a+b*Complex.tanh (c+d*x) ∈ Complex.slitPlane)
    (hu : -(a-b)*Complex.exp (2*(-c)+2*(-d)*x)/(a+b) ∈ Heads.polyLogPlane)
    (hv : -Complex.exp (2*(-c)+2*(-d)*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*Complex.tanh (c+d*t))
    let z := fun t => Complex.exp (2*(-c)+2*(-d)*t)
    let u := fun t => -(a-b)*z t/(a+b)
    let v := fun t => -z t
    HasDerivAt (fun t => t*(L t-Complex.log (1-u t)+Complex.log (1-v t))-
      (Heads.complexPolyLog 2 (u t)-Heads.complexPolyLog 2 (v t))/(2*(-d))) (L x) x := by
  dsimp only
  have hL (t : ℂ) : a+(-b)*Complex.tanh (-c+(-d)*t) = a+b*Complex.tanh (c+d*t) := by
    rw [show -c+(-d)*t = -(c+d*t) by ring, Complex.tanh_neg, neg_mul_neg]
  have hk : -d ≠ 0 := neg_ne_zero.mpr hd
  have h := rubiExtension03_05TanhLogExponentialBase_holds_complex a (-b) (-c) (-d)
    x hk (by simpa using hB)
    (by rwa [show -c+(-d)*x = -(c+d*x) by ring, Complex.cosh_neg]) (by rw [hL]; exact hU)
    (by simpa only [sub_eq_add_neg, neg_neg] using hu) hv
  simpa only [hL, sub_eq_add_neg, neg_neg] using h

/-- The weighted reduction on the reflected tanh chart over ℂ. -/
theorem rubiExtension03_05TanhLogExponentialReflectedWeight_holds_complex
    (a b c d e f x : ℂ) (m : ℕ) (hf : f ≠ 0) (N₁ N₂ : ℂ → ℂ)
    (hB : a+b ≠ 0) (hp : Complex.cosh (c+d*x) ≠ 0)
    (hU : a+b*Complex.tanh (c+d*x) ∈ Complex.slitPlane)
    (hu : -(a-b)*Complex.exp (2*(-c)+2*(-d)*x)/(a+b) ∈ Heads.polyLogPlane)
    (hv : -Complex.exp (2*(-c)+2*(-d)*x) ∈ Heads.polyLogPlane) :
    let L := fun t => Complex.log (a+b*Complex.tanh (c+d*t))
    let z := fun t => Complex.exp (2*(-c)+2*(-d)*t)
    let u := fun t => -(a-b)*z t/(a+b)
    let v := fun t => -z t
    HasDerivAt N₁ ((e+f*x)^m*Complex.log (1-u x)) x →
    HasDerivAt N₂ ((e+f*x)^m*Complex.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℂ)+1)) *
      (L t-Complex.log (1-u t)+Complex.log (1-v t))+N₁ t-N₂ t) ((e+f*x)^m*L x) x := by
  dsimp only
  intro hN₁ hN₂
  have hL (t : ℂ) : a+(-b)*Complex.tanh (-c+(-d)*t) = a+b*Complex.tanh (c+d*t) := by
    rw [show -c+(-d)*t = -(c+d*t) by ring, Complex.tanh_neg, neg_mul_neg]
  have h := rubiExtension03_05TanhLogExponentialWeight_holds_complex a (-b) (-c) (-d)
    e f x m hf N₁ N₂ (by simpa using hB)
    (by rwa [show -c+(-d)*x = -(c+d*x) by ring, Complex.cosh_neg]) (by rw [hL]; exact hU)
    (by simpa only [sub_eq_add_neg, neg_neg] using hu) hv (by simpa only [sub_eq_add_neg, neg_neg] using hN₁) hN₂
  simpa only [hL, sub_eq_add_neg, neg_neg] using h

end OSR.RubiExtension.Logarithms
