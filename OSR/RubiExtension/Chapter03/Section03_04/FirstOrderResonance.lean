module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

/-! # The first monomial order at the quadratic pole exponent

The first-order rule needs `r+1≠0`. At `r=-1` the logarithm itself is the
coordinate, and the primitive is quadratic in it. These identities also
cover the corresponding substitution where a released rule already applies. -/

namespace OSR.RubiExtension.Logarithms

open OSR.Calculus OSR.FractionalPower

private theorem square_finish {K : Type} [NontriviallyNormedField K] [CharZero K]
    {L : K → K} {q x beta g : K} (h : beta*g ≠ 0)
    (hL : HasDerivAt L (2*beta*g*x/q) x) :
    HasDerivAt (fun t => (L t)^2/(4*beta*g)) (x*L x/q) x := by
  apply ((hL.pow 2).div_const (4*beta*g)).congr_deriv
  field_simp [left_ne_zero_of_mul h, right_ne_zero_of_mul h]
  ring

/-- Q3 at the pole exponent, over the reals. -/
theorem firstOrderResonance_holds_real (a b c d f g p x : ℝ) (h : (b*p)*g ≠ 0)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x) :
    let L := logFactor PowerExtension.real Real.log a b c d f g p
    HasDerivAt (fun t => (L t)^2/(4*(b*p)*g)) (x*L x/quadratic f g x) x := by
  have dl := hasDerivAt_logFactor_real (a := a) (b := b) hD hW
  exact square_finish h (dl.congr_deriv (by ring))

/-- Q3 at the pole exponent, off the complex logarithm and power cuts. -/
theorem firstOrderResonance_holds_complex (a b c d f g p x : ℂ) (h : (b*p)*g ≠ 0)
    (hD : PowerExtension.complex.powDefined (d * quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane) :
    let L := logFactor PowerExtension.complex Complex.log a b c d f g p
    HasDerivAt (fun t => (L t)^2/(4*(b*p)*g)) (x*L x/quadratic f g x) x := by
  have dl := hasDerivAt_logFactor_complex (a := a) (b := b) hD hW
  exact square_finish h (dl.congr_deriv (by ring))

section Homogeneous

variable {K : Type} [NontriviallyNormedField K] [CharZero K] {I : FieldInterpretation K}
variable {P : PowerExtension I}

/-- At homogeneous resonance the shifted weight is locally constant. If the
log factor is varying, its square closes the integral without an auxiliary log. -/
private theorem homogeneous_log_square (laws : PowerDerivativeLaws I P)
    {g r x β : K} {m : ℤ} {L : K → K} (hQ : P.powDefined (quadratic 0 g x) r)
    (hn : (m : K)+1+2*r = 0) (hβ : β ≠ 0)
    (hL : HasDerivAt L (2*β*g*x/quadratic 0 g x) x) :
    HasDerivAt (fun t => weight P 0 g r (m+1) t * (L t)^2/(4*β))
      (weight P 0 g r m x * L x) x := by
  have hgx := laws.ne_zero _ _ hQ
  have hg : g ≠ 0 := by intro e; simp [e, quadratic] at hgx
  have hx : x ≠ 0 := by intro e; simp [e, quadratic] at hgx
  have hw := homogeneous_weight (m := m) laws hQ hx
  rw [hn, zero_mul] at hw
  have hm : x ^ (m+1) = x ^ m * x := by rw [zpow_add₀ hx, zpow_one]
  apply (((hw.mul (hL.pow 2)).div_const (4*β))).congr_deriv
  simp only [weight, Pi.mul_apply, quadratic, zero_add, hm, zero_mul, zero_add]
  field_simp
  norm_num
  ring

end Homogeneous

/-- The real homogeneous resonance, with the written log as the coordinate. -/
theorem homogeneous_log_square_holds_real (a b c d g p r x : ℝ) (m : ℤ)
    (hn : (m : ℝ)+1+2*r = 0) (hβ : b*p ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic 0 g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic 0 g x) p)
    (hW : 0 < logArgument PowerExtension.real c d 0 g p x) :
    let L := logFactor PowerExtension.real Real.log a b c d 0 g p
    HasDerivAt (fun t => weight PowerExtension.real 0 g r (m+1) t*(L t)^2/(4*(b*p)))
      (weight PowerExtension.real 0 g r m x * L x) x := by
  have hL := hasDerivAt_logFactor_real (a := a) (b := b) hD hW
  exact homogeneous_log_square PowerDerivativeLaws.real hQ hn hβ (hL.congr_deriv (by ring))

/-- The complex homogeneous resonance, off the written cuts. -/
theorem homogeneous_log_square_holds_complex (a b c d g p r x : ℂ) (m : ℤ)
    (hn : (m : ℂ)+1+2*r = 0) (hβ : b*p ≠ 0)
    (hQ : PowerExtension.complex.powDefined (quadratic 0 g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic 0 g x) p)
    (hW : logArgument PowerExtension.complex c d 0 g p x ∈ Complex.slitPlane) :
    let L := logFactor PowerExtension.complex Complex.log a b c d 0 g p
    HasDerivAt (fun t => weight PowerExtension.complex 0 g r (m+1) t*(L t)^2/(4*(b*p)))
      (weight PowerExtension.complex 0 g r m x * L x) x := by
  have hL := hasDerivAt_logFactor_complex (a := a) (b := b) hD hW
  exact homogeneous_log_square PowerDerivativeLaws.complex hQ hn hβ (hL.congr_deriv (by ring))

end OSR.RubiExtension.Logarithms
