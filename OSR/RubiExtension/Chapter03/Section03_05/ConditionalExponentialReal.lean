module

public import OSR.Heads.PolyLog
import OSR.RubiExtension.Chapter03.Section03_05.ExponentialHyperbolicLog

@[expose] public noncomputable section

/-! # Real statements of the direct hyperbolic logarithm results -/

namespace OSR.RubiExtension.Logarithms

theorem rubiExtension03_05TanhLogExponentialBase_result_holds_real
    (a b c d x : ℝ) (hd : d ≠ 0)
    (hb : a-b ≠ 0) (_hp : Real.cosh (c+d*x) ≠ 0) (_hw : 0 < a+b*Real.tanh (c+d*x))
    (h₁ : -(a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1) (h₂ : -Real.exp (2*c+2*d*x) < 1) :
    let z := fun t => Real.exp (2*c+2*d*t)
    let u := fun t => -(a+b)*z t/(a-b)
    let v := fun t => -z t
    let L := fun t => Real.log (a+b*Real.tanh (c+d*t))
    HasDerivAt (fun t => t*(L t-Real.log (1-u t)+Real.log (1-v t))-
      Heads.realPolyLog 2 (u t)/(2*d)+Heads.realPolyLog 2 (v t)/(2*d)) (L x) x := by
  have H := rubiExtension03_05TanhLogExponentialBase_holds_real a b c d x hd hb h₁ h₂
  dsimp only at H ⊢
  convert H using 1
  funext t
  ring

theorem rubiExtension03_05TanhLogExponentialWeight_result_holds_real
    (a b c d e f x : ℝ) (m : ℕ) (N₁ N₂ : ℝ → ℝ) (_hm : 0 < m) (hf : f ≠ 0)
    (hb : a-b ≠ 0) (_hp : Real.cosh (c+d*x) ≠ 0) (_hw : 0 < a+b*Real.tanh (c+d*x))
    (h₁ : -(a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1) (h₂ : -Real.exp (2*c+2*d*x) < 1) :
    let z := fun t => Real.exp (2*c+2*d*t)
    let u := fun t => -(a+b)*z t/(a-b)
    let v := fun t => -z t
    let L := fun t => Real.log (a+b*Real.tanh (c+d*t))
    HasDerivAt N₁ ((e+f*x)^m*Real.log (1-u x)) x →
    HasDerivAt N₂ ((e+f*x)^m*Real.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℝ)+1)) *
      (L t-Real.log (1-u t)+Real.log (1-v t))+N₁ t-N₂ t) ((e+f*x)^m*L x) x := by
  exact rubiExtension03_05TanhLogExponentialWeight_holds_real a b c d e f x m hf N₁ N₂ hb h₁ h₂

theorem rubiExtension03_05CothLogExponentialBase_result_holds_real
    (a b c d x : ℝ) (hd : d ≠ 0)
    (hb : a-b ≠ 0) (_hp : Real.sinh (c+d*x) ≠ 0) (_hw : 0 < a+b*RealFunctions.coth (c+d*x))
    (h₁ : (a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1) (h₂ : Real.exp (2*c+2*d*x) < 1) :
    let z := fun t => Real.exp (2*c+2*d*t)
    let u := fun t => (a+b)*z t/(a-b)
    let v := fun t => z t
    let L := fun t => Real.log (a+b*RealFunctions.coth (c+d*t))
    HasDerivAt (fun t => t*(L t-Real.log (1-u t)+Real.log (1-v t))-
      Heads.realPolyLog 2 (u t)/(2*d)+Heads.realPolyLog 2 (v t)/(2*d)) (L x) x := by
  have H := rubiExtension03_05CothLogExponentialBase_holds_real a b c d x hd hb h₁ h₂
  dsimp only at H ⊢
  convert H using 1
  funext t
  ring

theorem rubiExtension03_05CothLogExponentialWeight_result_holds_real
    (a b c d e f x : ℝ) (m : ℕ) (N₁ N₂ : ℝ → ℝ) (_hm : 0 < m) (hf : f ≠ 0)
    (hb : a-b ≠ 0) (_hp : Real.sinh (c+d*x) ≠ 0) (_hw : 0 < a+b*RealFunctions.coth (c+d*x))
    (h₁ : (a+b)*Real.exp (2*c+2*d*x)/(a-b) < 1) (h₂ : Real.exp (2*c+2*d*x) < 1) :
    let z := fun t => Real.exp (2*c+2*d*t)
    let u := fun t => (a+b)*z t/(a-b)
    let v := fun t => z t
    let L := fun t => Real.log (a+b*RealFunctions.coth (c+d*t))
    HasDerivAt N₁ ((e+f*x)^m*Real.log (1-u x)) x →
    HasDerivAt N₂ ((e+f*x)^m*Real.log (1-v x)) x →
    HasDerivAt (fun t => (e+f*t)^(m+1)/(f*((m : ℝ)+1)) *
      (L t-Real.log (1-u t)+Real.log (1-v t))+N₁ t-N₂ t) ((e+f*x)^m*L x) x := by
  exact rubiExtension03_05CothLogExponentialWeight_holds_real a b c d e f x m hf N₁ N₂ hb h₁ h₂

end OSR.RubiExtension.Logarithms
