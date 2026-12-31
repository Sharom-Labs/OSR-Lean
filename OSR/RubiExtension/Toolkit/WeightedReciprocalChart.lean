module

public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.WithExt
import OSR.RubiExtension.Toolkit.WeightedPole

@[expose] public section

/-! # The reciprocal symbolic-weight terminal in the original binomial -/
namespace OSR.RubiExtension.Toolkit

open OSR OSR.FractionalPower OSR.Toolkit

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
  {F : K → K → K → K → K} {Off : K → Prop}

/-- Keep the scale within the original symbolic monomial. Only the
integer pole order is applied to the slope outside the power. -/
theorem weighted_quadratic_reciprocal_chart (L : PowerDerivativeLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) {x g m a b : K}
    (k : ℤ) (hb : b ≠ 0) (h : P.powDefined (g*x) m)
    (hparam : ¬IsNonpositiveInteger ((m+((1-2*k : ℤ) : K))/(-2)))
    (harg : Off (-a/(b*x^2))) :
    let j : ℤ := 1-2*k
    let q : K := (m+j)/(-2)
    HasDerivAt (fun t => b^(-k)*(t^j*P.pow (g*t) m*F k q (q+1) (-a/(b*t^2))/(m+j)))
      (P.pow (g*x) m*(a+b*x^2)^(-k)) x := by
  intro j q
  have hz (t : K) : (-a/b)*t^(-2 : ℤ) = -a/(b*t^2) := by
    rw [zpow_neg,zpow_ofNat,div_mul_eq_div_div,div_eq_mul_inv ((-a/b) : K)]
  have hD := (weighted_pole_reciprocal L H (r := -a/b) k h hparam
    (by rw [hz]; exact harg)).const_mul (b^(-k))
  simp only [hz] at hD
  refine hD.congr_deriv ?_
  have he : b*(x^2-(-a/b)) = a+b*x^2 := by field_simp [hb]; ring
  rw [← he,mul_zpow]
  ring

/-- Real reciprocal terminal on the real Gauss chart. -/
theorem weighted_quadratic_reciprocal_real (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real [Heads.hypergeometric2F1]) {x g m a b : ℝ}
    (k : ℤ) (hb : b ≠ 0) (h : (PowerExtension.realWithHeads E).powDefined (g*x) m)
    (hparam : ¬IsNonpositiveInteger ((m+((1-2*k : ℤ) : ℝ))/(-2))) (harg : -a/(b*x^2) < 1) :
    let j : ℤ := 1-2*k
    let q : ℝ := (m+j)/(-2)
    HasDerivAt (fun t => b^(-k)*(t^j*(PowerExtension.realWithHeads E).pow (g*t) m*
      realHypergeometric2F1 k q (q+1) (-a/(b*t^2))/(m+j)))
      ((PowerExtension.realWithHeads E).pow (g*x) m*(a+b*x^2)^(-k)) x :=
  weighted_quadratic_reciprocal_chart (PowerDerivativeLaws.realWithHeads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp) hE) k hb h hparam harg

/-- Complex reciprocal terminal on the principal Gauss chart. -/
theorem weighted_quadratic_reciprocal_complex (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex [Heads.hypergeometric2F1]) {x g m a b : ℂ}
    (k : ℤ) (hb : b ≠ 0) (h : (PowerExtension.complexWithHeads E).powDefined (g*x) m)
    (hparam : ¬IsNonpositiveInteger ((m+((1-2*k : ℤ) : ℂ))/(-2)))
    (harg : 1-(-a/(b*x^2)) ∈ Complex.slitPlane) :
    let j : ℤ := 1-2*k
    let q : ℂ := (m+j)/(-2)
    HasDerivAt (fun t => b^(-k)*(t^j*(PowerExtension.complexWithHeads E).pow (g*t) m*
      hypergeometric2F1 k q (q+1) (-a/(b*t^2))/(m+j)))
      ((PowerExtension.complexWithHeads E).pow (g*x) m*(a+b*x^2)^(-k)) x :=
  weighted_quadratic_reciprocal_chart (PowerDerivativeLaws.complexWithHeads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp) hE) k hb h hparam harg

end OSR.RubiExtension.Toolkit
