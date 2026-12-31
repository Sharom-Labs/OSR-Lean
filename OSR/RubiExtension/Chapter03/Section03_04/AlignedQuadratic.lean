module

public import OSR.FractionalPower.Toolkit
public import OSR.Heads.PolyLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.InverseFunctions
import OSR.Toolkit.Algebraic
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.InverseHyperbolicTangent

@[expose] public noncomputable section

/-! # A power of a quadratic times a logarithm of the same quadratic -/

namespace OSR.RubiExtension.Logarithms

open OSR.Calculus OSR.FractionalPower

section Definitions
variable {K : Type} [Field K] {I : FieldInterpretation K}

def quadratic (f g x : K) : K := f + g * x ^ 2

def logArgument (P : PowerExtension I) (c d f g p x : K) : K :=
  c * P.pow (d * quadratic f g x) p

def logFactor (P : PowerExtension I) (log : K → K) (a b c d f g p x : K) : K :=
  a + b * log (logArgument P c d f g p x)

def weight (P : PowerExtension I) (f g r : K) (m : ℤ) (x : K) : K :=
  x ^ m * P.pow (quadratic f g x) r

end Definitions

section Calculus
variable {K : Type} [NontriviallyNormedField K] [CharZero K] {I : FieldInterpretation K}
variable {P : PowerExtension I}

omit [CharZero K] in
private theorem quadratic_derivative (f g x : K) :
    HasDerivAt (quadratic f g) (2 * g * x) x := by
  unfold quadratic
  convert (((hasDerivAt_id' x).pow 2).const_mul g).const_add f using 1; ring

private theorem factor_derivative (laws : PowerDerivativeLaws I P)
    {log : K → K} {a b c d f g p x : K}
    (hp : P.powDefined (d * quadratic f g x) p)
    (hw : logArgument P c d f g p x ≠ 0)
    (hl : HasDerivAt log (logArgument P c d f g p x)⁻¹ (logArgument P c d f g p x)) :
    HasDerivAt (logFactor P log a b c d f g p) (2 * b * p * g * x / quadratic f g x) x := by
  have hd := laws.ne_zero _ _ hp
  have hq := right_ne_zero_of_mul hd
  have hd0 := left_ne_zero_of_mul hd
  have hc := left_ne_zero_of_mul hw
  have hpow := right_ne_zero_of_mul hw
  have harg := (laws.hasDerivAt_comp_div (f := fun t => d * quadratic f g t) hp ((quadratic_derivative f g x).const_mul d)).const_mul c
  apply (((hl.comp x harg).const_mul b).const_add a).congr_deriv
  change b * ((c * P.pow (d * quadratic f g x) p)⁻¹ *
    (c * (p * P.pow (d * quadratic f g x) p * (d * (2 * g * x)) / (d * quadratic f g x)))) = _
  field_simp

private theorem shifted_power (laws : PowerDerivativeLaws I P) {f g r x : K}
    (hq : P.powDefined (quadratic f g x) r) :
    HasDerivAt (fun t => P.pow (quadratic f g t) (r+1))
      ((r+1) * P.pow (quadratic f g x) r * (2*g*x)) x := by
  have hx := laws.ne_zero _ _ hq
  apply (laws.hasDerivAt_comp_div (laws.defined_add_one hq) (quadratic_derivative f g x)).congr_deriv
  rw [laws.pow_add_one r hx]
  field_simp

private theorem order_boundary (laws : PowerDerivativeLaws I P)
    {f g r x beta : K} {L : K → K} {j : ℤ}
    (hq : P.powDefined (quadratic f g x) r) (hx : x ≠ 0 ∨ 1 ≤ j)
    (hL : HasDerivAt L (2*beta*g*x / quadratic f g x) x) :
    HasDerivAt (fun t => weight P f g (r+1) j t * L t)
      (((j : K) + 2*(r+1))*g * (weight P f g r (j+1) x * L x) +
       (j : K)*f * (weight P f g r (j-1) x * L x) +
       2*beta*g * weight P f g r (j+1) x) x := by
  have hx0 : x ≠ 0 ∨ 0 ≤ j := hx.imp_right (by omega)
  have hj : x ^ j = x ^ (j-1) * x := by
    simpa only [sub_add_cancel] using OSR.WeightedTrinomial.zpow_add_one_of_ne_zero_or_nonneg x (j-1)
      (hx.imp_right (by omega))
  have hj' := OSR.WeightedTrinomial.zpow_add_one_of_ne_zero_or_nonneg x j hx0
  have hz := laws.ne_zero _ _ hq
  apply (((hasDerivAt_zpow j x hx0).mul (shifted_power laws hq)).mul hL).congr_deriv
  unfold weight
  simp only [Pi.mul_apply]

  rw [laws.pow_add_one r hz, hj', hj]
  field_simp
  unfold quadratic
  ring

/-- Derivative of the bare boundary term shared by the two monomial steps. -/
theorem bare_order_boundary (laws : PowerDerivativeLaws I P)
    {f g r x : K} {j : ℤ} (hq : P.powDefined (quadratic f g x) r)
    (hx : x ≠ 0 ∨ 1 ≤ j) :
    HasDerivAt (weight P f g (r+1) j)
      (((j : K)+2*(r+1))*g * weight P f g r (j+1) x +
       (j : K)*f * weight P f g r (j-1) x) x := by
  have hL : HasDerivAt (fun _ : K => (1 : K)) (2*0*g*x/quadratic f g x) x := by
    simpa using hasDerivAt_const x (1 : K)
  simpa using order_boundary (beta := 0) laws hq hx hL

/-- Q1 monomial lowering with a specified logarithmic derivative. -/
theorem order_down (laws : PowerDerivativeLaws I P)
    {f g r x beta : K} {L U V : K → K} {j : ℤ} (hj : 1 ≤ j)
    (hq : P.powDefined (quadratic f g x) r) (h : ((j : K)+2*(r+1))*g ≠ 0)
    (hL : HasDerivAt L (2*beta*g*x / quadratic f g x) x)
    (hU : HasDerivAt U (weight P f g r (j-1) x * L x) x)
    (hV : HasDerivAt V (weight P f g r (j+1) x) x) :
    HasDerivAt (fun t => (weight P f g (r+1) j t * L t - (j : K)*f*U t - 2*beta*g*V t) /
      (((j : K)+2*(r+1))*g)) (weight P f g r (j+1) x * L x) x := by
  have hb := order_boundary laws hq (.inr hj) hL
  apply (((hb.sub (hU.const_mul ((j : K)*f))).sub (hV.const_mul (2*beta*g))).div_const _).congr_deriv
  apply (div_eq_iff h).2
  ring

/-- Q1 monomial raising with a specified logarithmic derivative. -/
theorem order_up (laws : PowerDerivativeLaws I P)
    {f g r x beta : K} {L U V : K → K} {j : ℤ}
    (hq : P.powDefined (quadratic f g x) r) (hx : x ≠ 0) (h : (j : K)*f ≠ 0)
    (hL : HasDerivAt L (2*beta*g*x / quadratic f g x) x)
    (hU : HasDerivAt U (weight P f g r (j+1) x * L x) x)
    (hV : HasDerivAt V (weight P f g r (j+1) x) x) :
    HasDerivAt (fun t => (weight P f g (r+1) j t * L t - ((j : K)+2*(r+1))*g*U t -
      2*beta*g*V t) / ((j : K)*f)) (weight P f g r (j-1) x * L x) x := by
  have hb := order_boundary (j := j) laws hq (.inl hx) hL
  apply (((hb.sub (hU.const_mul (((j : K)+2*(r+1))*g))).sub
    (hV.const_mul (2*beta*g))).div_const _).congr_deriv
  apply (div_eq_iff h).2
  ring

/-- At half-power order `m = -2`, Q1 raising has no logarithmic child.
The even terminal is a bare radical primitive even when the even
logarithmic terminal would require a different chart. -/
theorem half_power_order_up_at_neg_two (laws : PowerDerivativeLaws I P)
    {f g x beta : K} {L V : K → K}
    (hq : P.powDefined (quadratic f g x) (-1/2)) (hx : x ≠ 0) (hf : f ≠ 0)
    (hL : HasDerivAt L (2*beta*g*x / quadratic f g x) x)
    (hV : HasDerivAt V (weight P f g (-1/2) 0 x) x) :
    HasDerivAt (fun t => (weight P f g ((-1/2)+1) (-1) t * L t - 2*beta*g*V t) / (-f))
      (weight P f g (-1/2) (-2) x * L x) x := by
  have hb := order_boundary (j := -1) laws hq (.inl hx) hL
  have e : (((-1 : ℤ) : K)+2*((-1/2 : K)+1))*g = 0 := by push_cast; ring
  rw [e] at hb
  simp only [Int.cast_neg, Int.cast_one, neg_add_cancel, zero_mul, zero_add] at hb
  have h := ((hb.sub (hV.const_mul (2*beta*g))).div_const (-f))
  apply h.congr_deriv
  apply (div_eq_iff (neg_ne_zero.mpr hf)).2
  ring

/-- Q3 with a specified logarithmic derivative. -/
theorem first_order (laws : PowerDerivativeLaws I P) {f g r x beta : K} {L : K → K}
    (hq : P.powDefined (quadratic f g x) r) (h : g*(r+1) ≠ 0)
    (hL : HasDerivAt L (2*beta*g*x / quadratic f g x) x) :
    HasDerivAt (fun t => P.pow (quadratic f g t) (r+1) * (L t - beta/(r+1)) / (2*g*(r+1)))
      (weight P f g r 1 x * L x) x := by
  have hr := right_ne_zero_of_mul h
  have hg := left_ne_zero_of_mul h
  have hz := laws.ne_zero _ _ hq
  apply (((shifted_power laws hq).mul (hL.sub_const (beta/(r+1)))).div_const _).congr_deriv
  simp only [weight, zpow_one, laws.pow_add_one r hz]
  field_simp [hg, hr, hz]
  ring

omit [CharZero K] in private theorem root_boundary (laws : PowerDerivativeLaws I P) {f g r x beta : K}
    {L : K → K} {m : ℤ} (hQ : P.powDefined (quadratic f g x) r)
    (hx : x ≠ 0 ∨ 0 ≤ m) (hL : HasDerivAt L (2*beta*g*x / quadratic f g x) x) :
    HasDerivAt (fun t => weight P f g r (m+1) t * L t)
      ((((m : K)+1+2*r)*weight P f g r m x - 2*r*f*weight P f g (r-1) m x) * L x +
        2*beta*(weight P f g r m x - f*weight P f g (r-1) m x)) x := by
  have hz := laws.ne_zero _ _ hQ
  have hw := OSR.WeightedTrinomial.zpow_add_one_of_ne_zero_or_nonneg x m hx
  have hp := laws.hasDerivAt_comp_div (f := quadratic f g) hQ (quadratic_derivative f g x)
  apply (((hasDerivAt_zpow (m+1) x (hx.imp_right (by omega))).mul hp).mul hL).congr_deriv
  simp only [weight, Pi.mul_apply, add_sub_cancel_right, Int.cast_add, Int.cast_one, hw,
    laws.pow_sub_one r hz]
  field_simp
  unfold quadratic
  ring

omit [CharZero K] in
/-- Bare boundary term for lowering or raising the radical order. -/
theorem bare_root_boundary (laws : PowerDerivativeLaws I P) {f g r x : K}
    {m : ℤ} (hQ : P.powDefined (quadratic f g x) r) (hx : x ≠ 0 ∨ 0 ≤ m) :
    HasDerivAt (weight P f g r (m+1))
      (((m : K)+1+2*r)*weight P f g r m x - 2*r*f*weight P f g (r-1) m x) x := by
  have hL : HasDerivAt (fun _ : K => (1 : K)) (2*0*g*x/quadratic f g x) x := by
    simpa using hasDerivAt_const x (1 : K)
  simpa using root_boundary (beta := 0) laws hQ hx hL

omit [CharZero K] in
/-- Q2 quadratic lowering with a specified logarithmic derivative. -/
theorem root_down (laws : PowerDerivativeLaws I P) {f g r x beta : K}
    {L U V W : K → K} {m : ℤ} (hQ : P.powDefined (quadratic f g x) r)
    (hx : x ≠ 0 ∨ 0 ≤ m) (h : (m : K)+1+2*r ≠ 0)
    (hL : HasDerivAt L (2*beta*g*x / quadratic f g x) x)
    (hU : HasDerivAt U (weight P f g (r-1) m x * L x) x)
    (hV : HasDerivAt V (weight P f g r m x) x)
    (hW : HasDerivAt W (weight P f g (r-1) m x) x) :
    HasDerivAt (fun t => (weight P f g r (m+1) t * L t + 2*r*f*U t -
      2*beta*(V t-f*W t))/((m : K)+1+2*r)) (weight P f g r m x * L x) x := by
  have hb := root_boundary (m := m) laws hQ hx hL
  have hB := (hV.sub (hW.const_mul f)).const_mul (2*beta)
  apply (((hb.add (hU.const_mul (2*r*f))).sub hB).div_const _).congr_deriv
  apply (div_eq_iff h).2
  ring

omit [CharZero K] in
/-- Q2 quadratic raising with a specified logarithmic derivative. -/
theorem root_up (laws : PowerDerivativeLaws I P) {f g r x beta : K}
    {L U V W : K → K} {m : ℤ} (hQ : P.powDefined (quadratic f g x) r)
    (hx : x ≠ 0 ∨ 0 ≤ m) (h : 2*(r+1)*f ≠ 0)
    (hL : HasDerivAt L (2*beta*g*x / quadratic f g x) x)
    (hU : HasDerivAt U (weight P f g (r+1) m x * L x) x)
    (hV : HasDerivAt V (weight P f g (r+1) m x) x)
    (hW : HasDerivAt W (weight P f g r m x) x) :
    HasDerivAt (fun t => (((m : K)+1+2*(r+1))*U t - weight P f g (r+1) (m+1) t * L t +
      2*beta*(V t-f*W t))/(2*(r+1)*f)) (weight P f g r m x * L x) x := by
  have hb := root_boundary (m := m) laws (laws.defined_add_one hQ) hx hL
  simp only [add_sub_cancel_right] at hb
  have hB := (hV.sub (hW.const_mul f)).const_mul (2*beta)
  apply ((((hU.const_mul ((m : K)+1+2*(r+1))).sub hb).add hB).div_const _).congr_deriv
  apply (div_eq_iff h).2
  ring

private theorem homogeneous_quotient {g x : K} (hg : g ≠ 0) (hx : x ≠ 0) :
    2 * g * x / quadratic 0 g x = 2 / x := by
  simp only [quadratic, zero_add]
  field_simp

/-- Differentiation of the shifted monomial factor in the homogeneous case. -/
theorem homogeneous_weight (laws : PowerDerivativeLaws I P) {g r x : K} {m : ℤ}
    (hQ : P.powDefined (quadratic 0 g x) r) (hx : x ≠ 0) :
    HasDerivAt (weight P 0 g r (m+1)) (((m : K)+1+2*r)*weight P 0 g r m x) x := by
  have hz := laws.ne_zero _ _ hQ
  have hp := laws.hasDerivAt_comp_div (f := quadratic 0 g) hQ (quadratic_derivative 0 g x)
  have hw := OSR.WeightedTrinomial.zpow_add_one_of_ne_zero_or_nonneg x m (.inl hx)
  apply ((hasDerivAt_zpow (m+1) x (.inl hx)).mul hp).congr_deriv
  simp only [weight, Pi.mul_apply, add_sub_cancel_right, Int.cast_add, Int.cast_one, hw]
  have hg : g ≠ 0 := fun h => hz (by simp [quadratic, h])
  rw [show r * P.pow (quadratic 0 g x) r * (2*g*x) / quadratic 0 g x =
    r * P.pow (quadratic 0 g x) r * (2 / x) by
      rw [← homogeneous_quotient hg hx]; ring]
  field_simp

private theorem homogeneous_nonresonant (laws : PowerDerivativeLaws I P) {g r x beta : K}
    {m : ℤ} {L : K → K} (hQ : P.powDefined (quadratic 0 g x) r) (hx : x ≠ 0)
    (hn : (m : K)+1+2*r ≠ 0) (hL : HasDerivAt L (2*beta/x) x) :
    HasDerivAt (fun t => weight P 0 g r (m+1) t *
      (L t - 2*beta/((m : K)+1+2*r))/((m : K)+1+2*r)) (weight P 0 g r m x * L x) x := by
  apply (((homogeneous_weight (m := m) laws hQ hx).mul
    (hL.sub_const (2*beta/((m : K)+1+2*r)))).div_const _).congr_deriv
  have hw := OSR.WeightedTrinomial.zpow_add_one_of_ne_zero_or_nonneg x m (.inl hx)
  apply (div_eq_iff hn).2
  simp only [weight, Pi.mul_apply, hw]
  field_simp
  ring

private theorem homogeneous_resonant (laws : PowerDerivativeLaws I P) {g r x beta : K}
    {m : ℤ} {L l : K → K} (hQ : P.powDefined (quadratic 0 g x) r) (hx : x ≠ 0)
    (hn : (m : K)+1+2*r = 0) (hL : HasDerivAt L (2*beta/x) x)
    (hl : HasDerivAt l (1/x) x) :
    HasDerivAt (fun t => weight P 0 g r (m+1) t * (L t*l t - beta*(l t)^2))
      (weight P 0 g r m x * L x) x := by
  have h := homogeneous_weight (m := m) laws hQ hx
  rw [hn, zero_mul] at h
  have hw := OSR.WeightedTrinomial.zpow_add_one_of_ne_zero_or_nonneg x m (.inl hx)
  apply (h.mul ((hL.mul hl).sub ((hl.pow 2).const_mul beta))).congr_deriv
  simp only [weight, Pi.mul_apply, hw, zero_mul, add_zero]
  field_simp
  ring

theorem arcsinh_primitive {A L B D : K → K} {x q beta v : K}
    (hv : v ≠ 0) (hA : HasDerivAt A (v*q) x)
    (hB : HasDerivAt B (v*q*(2*beta)) x)
    (hD : HasDerivAt D (2*v*q*(L x-B x)) x) :
    HasDerivAt (fun t => (A t*B t - beta*(A t)^2 + D t/2)/v) (q*L x) x := by
  apply ((((hA.mul hB).sub ((hA.pow 2).const_mul beta)).add (hD.div_const 2)).div_const v).congr_deriv
  apply (div_eq_iff hv).2
  ring

end Calculus

/-- Q1, lower a positive monomial order. -/
theorem rubiExtension03_04LowerXOrder_holds_real
    (a b c d f g p r x : ℝ) (j : ℤ)
    (hj : 1 ≤ j) (h : ((j : ℝ)+2*(r+1))*g ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x) :
  let L := logFactor PowerExtension.real Real.log a b c d f g p
  ∀ U V : ℝ → ℝ,
    HasDerivAt U (weight PowerExtension.real f g r (j-1) x * L x) x →
    HasDerivAt V (weight PowerExtension.real f g r (j+1) x) x →
    HasDerivAt (fun t => (weight PowerExtension.real f g (r+1) j t * L t -
      (j : ℝ)*f*U t - 2*(b*p)*g*V t) / (((j : ℝ)+2*(r+1))*g)) (weight PowerExtension.real f g r (j+1) x * L x) x := by
  dsimp
  intro U V hU hV
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.real hD
    (hW.ne') (Real.hasDerivAt_log hW.ne')
  have hL' : HasDerivAt (logFactor PowerExtension.real Real.log a b c d f g p)
      (2*(b*p)*g*x / quadratic f g x) x := hL.congr_deriv (by ring)
  exact order_down PowerDerivativeLaws.real hj hQ h hL' hU hV

/-- Q1, raise a negative monomial order toward −1 or 0. -/
theorem rubiExtension03_04RaiseXOrder_holds_real
    (a b c d f g p r x : ℝ) (j : ℤ)
    (_hj : j ≤ -1) (hx : x ≠ 0) (h : (j : ℝ)*f ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x) :
  let L := logFactor PowerExtension.real Real.log a b c d f g p
  ∀ U V : ℝ → ℝ,
    HasDerivAt U (weight PowerExtension.real f g r (j+1) x * L x) x →
    HasDerivAt V (weight PowerExtension.real f g r (j+1) x) x →
    HasDerivAt (fun t => (weight PowerExtension.real f g (r+1) j t * L t -
      ((j : ℝ)+2*(r+1))*g*U t - 2*(b*p)*g*V t) / ((j : ℝ)*f)) (weight PowerExtension.real f g r (j-1) x * L x) x := by
  dsimp
  intro U V hU hV
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.real hD
    (hW.ne') (Real.hasDerivAt_log hW.ne')
  have hL' : HasDerivAt (logFactor PowerExtension.real Real.log a b c d f g p)
      (2*(b*p)*g*x / quadratic f g x) x := hL.congr_deriv (by ring)
  exact order_up PowerDerivativeLaws.real hQ hx h hL' hU hV

/-- Q3, integrate the first monomial order. -/
theorem rubiExtension03_04FirstXOrder_holds_real
    (a b c d f g p r x : ℝ)
    (h : g*(r+1) ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x) :
  let L := logFactor PowerExtension.real Real.log a b c d f g p
  HasDerivAt (fun t => PowerExtension.real.pow (quadratic f g t) (r+1) *
    (L t - b*p/(r+1)) / (2*g*(r+1))) (weight PowerExtension.real f g r 1 x * L x) x := by
  dsimp
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.real hD
    (hW.ne') (Real.hasDerivAt_log hW.ne')
  have hL' : HasDerivAt (logFactor PowerExtension.real Real.log a b c d f g p)
      (2*(b*p)*g*x / quadratic f g x) x := hL.congr_deriv (by ring)
  exact first_order PowerDerivativeLaws.real hQ h hL'

/-- Q1, lower a positive monomial order. -/
theorem rubiExtension03_04LowerXOrder_holds_complex
    (a b c d f g p r x : ℂ) (j : ℤ)
    (hj : 1 ≤ j) (h : ((j : ℂ)+2*(r+1))*g ≠ 0)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane) :
  let L := logFactor PowerExtension.complex Complex.log a b c d f g p
  ∀ U V : ℂ → ℂ,
    HasDerivAt U (weight PowerExtension.complex f g r (j-1) x * L x) x →
    HasDerivAt V (weight PowerExtension.complex f g r (j+1) x) x →
    HasDerivAt (fun t => (weight PowerExtension.complex f g (r+1) j t * L t -
      (j : ℂ)*f*U t - 2*(b*p)*g*V t) / (((j : ℂ)+2*(r+1))*g)) (weight PowerExtension.complex f g r (j+1) x * L x) x := by
  dsimp
  intro U V hU hV
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.complex hD
    (Complex.slitPlane_ne_zero hW) (Complex.hasDerivAt_log hW)
  have hL' : HasDerivAt (logFactor PowerExtension.complex Complex.log a b c d f g p)
      (2*(b*p)*g*x / quadratic f g x) x := hL.congr_deriv (by ring)
  exact order_down PowerDerivativeLaws.complex hj hQ h hL' hU hV

/-- Q1, raise a negative monomial order toward −1 or 0. -/
theorem rubiExtension03_04RaiseXOrder_holds_complex
    (a b c d f g p r x : ℂ) (j : ℤ)
    (_hj : j ≤ -1) (hx : x ≠ 0) (h : (j : ℂ)*f ≠ 0)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane) :
  let L := logFactor PowerExtension.complex Complex.log a b c d f g p
  ∀ U V : ℂ → ℂ,
    HasDerivAt U (weight PowerExtension.complex f g r (j+1) x * L x) x →
    HasDerivAt V (weight PowerExtension.complex f g r (j+1) x) x →
    HasDerivAt (fun t => (weight PowerExtension.complex f g (r+1) j t * L t -
      ((j : ℂ)+2*(r+1))*g*U t - 2*(b*p)*g*V t) / ((j : ℂ)*f)) (weight PowerExtension.complex f g r (j-1) x * L x) x := by
  dsimp
  intro U V hU hV
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.complex hD
    (Complex.slitPlane_ne_zero hW) (Complex.hasDerivAt_log hW)
  have hL' : HasDerivAt (logFactor PowerExtension.complex Complex.log a b c d f g p)
      (2*(b*p)*g*x / quadratic f g x) x := hL.congr_deriv (by ring)
  exact order_up PowerDerivativeLaws.complex hQ hx h hL' hU hV

/-- Q3, integrate the first monomial order. -/
theorem rubiExtension03_04FirstXOrder_holds_complex
    (a b c d f g p r x : ℂ)
    (h : g*(r+1) ≠ 0)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane) :
  let L := logFactor PowerExtension.complex Complex.log a b c d f g p
  HasDerivAt (fun t => PowerExtension.complex.pow (quadratic f g t) (r+1) *
    (L t - b*p/(r+1)) / (2*g*(r+1))) (weight PowerExtension.complex f g r 1 x * L x) x := by
  dsimp
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.complex hD
    (Complex.slitPlane_ne_zero hW) (Complex.hasDerivAt_log hW)
  have hL' : HasDerivAt (logFactor PowerExtension.complex Complex.log a b c d f g p)
      (2*(b*p)*g*x / quadratic f g x) x := hL.congr_deriv (by ring)
  exact first_order PowerDerivativeLaws.complex hQ h hL'

/-- Q2: lower the quadratic order by one without changing the monomial order. -/
theorem rubi_extension_03_04_lower_quadratic_order_holds_real
    (a b c d f g p r x : ℝ) (m : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) (h : (m : ℝ)+1+2*r ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x) :
  let L := logFactor PowerExtension.real Real.log a b c d f g p
  ∀ U V W : ℝ → ℝ,
    HasDerivAt U (weight PowerExtension.real f g (r-1) m x * L x) x →
    HasDerivAt V (weight PowerExtension.real f g (r) m x) x →
    HasDerivAt W (weight PowerExtension.real f g (r-1) m x) x →
    HasDerivAt (fun t => (weight PowerExtension.real f g r (m+1) t * L t + 2*r*f*U t - 2*(b*p)*(V t-f*W t)) / ((m : ℝ)+1+2*r))
      (weight PowerExtension.real f g r m x * L x) x := by
  dsimp
  intro U V W hU hV hW'
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.real hD
    (hW.ne') (Real.hasDerivAt_log hW.ne')
  have hL' : HasDerivAt (logFactor PowerExtension.real Real.log a b c d f g p)
      (2*(b*p)*g*x / quadratic f g x) x := hL.congr_deriv (by ring)
  exact root_down PowerDerivativeLaws.real hQ hx h hL' hU hV hW'

/-- Q2: raise the quadratic order by one without changing the monomial order. -/
theorem rubi_extension_03_04_raise_quadratic_order_holds_real
    (a b c d f g p r x : ℝ) (m : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) (h : 2*(r+1)*f ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x) :
  let L := logFactor PowerExtension.real Real.log a b c d f g p
  ∀ U V W : ℝ → ℝ,
    HasDerivAt U (weight PowerExtension.real f g (r+1) m x * L x) x →
    HasDerivAt V (weight PowerExtension.real f g (r+1) m x) x →
    HasDerivAt W (weight PowerExtension.real f g (r) m x) x →
    HasDerivAt (fun t => (((m : ℝ)+1+2*(r+1))*U t - weight PowerExtension.real f g (r+1) (m+1) t * L t + 2*(b*p)*(V t-f*W t)) / (2*(r+1)*f))
      (weight PowerExtension.real f g r m x * L x) x := by
  dsimp
  intro U V W hU hV hW'
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.real hD
    (hW.ne') (Real.hasDerivAt_log hW.ne')
  have hL' : HasDerivAt (logFactor PowerExtension.real Real.log a b c d f g p)
      (2*(b*p)*g*x / quadratic f g x) x := hL.congr_deriv (by ring)
  exact root_up PowerDerivativeLaws.real hQ hx h hL' hU hV hW'

/-- Q2: lower the quadratic order by one without changing the monomial order. -/
theorem rubi_extension_03_04_lower_quadratic_order_holds_complex
    (a b c d f g p r x : ℂ) (m : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) (h : (m : ℂ)+1+2*r ≠ 0)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane) :
  let L := logFactor PowerExtension.complex Complex.log a b c d f g p
  ∀ U V W : ℂ → ℂ,
    HasDerivAt U (weight PowerExtension.complex f g (r-1) m x * L x) x →
    HasDerivAt V (weight PowerExtension.complex f g (r) m x) x →
    HasDerivAt W (weight PowerExtension.complex f g (r-1) m x) x →
    HasDerivAt (fun t => (weight PowerExtension.complex f g r (m+1) t * L t + 2*r*f*U t - 2*(b*p)*(V t-f*W t)) / ((m : ℂ)+1+2*r))
      (weight PowerExtension.complex f g r m x * L x) x := by
  dsimp
  intro U V W hU hV hW'
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.complex hD
    (Complex.slitPlane_ne_zero hW) (Complex.hasDerivAt_log hW)
  have hL' : HasDerivAt (logFactor PowerExtension.complex Complex.log a b c d f g p)
      (2*(b*p)*g*x / quadratic f g x) x := hL.congr_deriv (by ring)
  exact root_down PowerDerivativeLaws.complex hQ hx h hL' hU hV hW'

/-- Q2: raise the quadratic order by one without changing the monomial order. -/
theorem rubi_extension_03_04_raise_quadratic_order_holds_complex
    (a b c d f g p r x : ℂ) (m : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) (h : 2*(r+1)*f ≠ 0)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane) :
  let L := logFactor PowerExtension.complex Complex.log a b c d f g p
  ∀ U V W : ℂ → ℂ,
    HasDerivAt U (weight PowerExtension.complex f g (r+1) m x * L x) x →
    HasDerivAt V (weight PowerExtension.complex f g (r+1) m x) x →
    HasDerivAt W (weight PowerExtension.complex f g (r) m x) x →
    HasDerivAt (fun t => (((m : ℂ)+1+2*(r+1))*U t - weight PowerExtension.complex f g (r+1) (m+1) t * L t + 2*(b*p)*(V t-f*W t)) / (2*(r+1)*f))
      (weight PowerExtension.complex f g r m x * L x) x := by
  dsimp
  intro U V W hU hV hW'
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.complex hD
    (Complex.slitPlane_ne_zero hW) (Complex.hasDerivAt_log hW)
  have hL' : HasDerivAt (logFactor PowerExtension.complex Complex.log a b c d f g p)
      (2*(b*p)*g*x / quadratic f g x) x := hL.congr_deriv (by ring)
  exact root_up PowerDerivativeLaws.complex hQ hx h hL' hU hV hW'

/-- Q0: the homogeneous quadratic, away from resonance. -/
theorem rubiExtension03_04Homogeneous_holds_real
    (a b c d g p r x : ℝ) (m : ℤ) (hg : g ≠ 0) (hx : x ≠ 0)
    (hn : (m : ℝ)+1+2*r ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic 0 g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic 0 g x) p)
    (hW : 0 < logArgument PowerExtension.real c d 0 g p x) :
  let L := logFactor PowerExtension.real Real.log a b c d 0 g p
  HasDerivAt (fun t => weight PowerExtension.real 0 g (r) (m+1) t *
      (L t - 2*(b*p)/((m : ℝ)+1+2*r))/((m : ℝ)+1+2*r))
      (weight PowerExtension.real 0 g r m x * L x) x := by
  dsimp
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.real hD
    (hW.ne') (Real.hasDerivAt_log hW.ne')
  have hL' : HasDerivAt (logFactor PowerExtension.real Real.log a b c d 0 g p) (2*(b*p)/x) x := by
    apply hL.congr_deriv
    rw [show 2*b*p*g*x / quadratic 0 g x = (b*p)*(2*g*x / quadratic 0 g x) by ring,
      homogeneous_quotient hg hx]
    ring
  exact homogeneous_nonresonant PowerDerivativeLaws.real hQ hx hn hL'

/-- Q0: the homogeneous quadratic, at resonance. -/
theorem rubi_extension_03_04_homogeneous_resonant_holds_real
    (a b c d g p r x : ℝ) (m : ℤ) (hg : g ≠ 0) (hx : x ≠ 0)
    (hn : (m : ℝ)+1+2*r = 0)
    (hQ : PowerExtension.real.powDefined (quadratic 0 g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic 0 g x) p)
    (hW : 0 < logArgument PowerExtension.real c d 0 g p x) :
  let L := logFactor PowerExtension.real Real.log a b c d 0 g p
  let l := fun t => Real.log (t)
  HasDerivAt (fun t => weight PowerExtension.real 0 g (r) (m+1) t *
      (L t*l t - b*p*(l t)^2))
      (weight PowerExtension.real 0 g r m x * L x) x := by
  dsimp
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.real hD
    (hW.ne') (Real.hasDerivAt_log hW.ne')
  have hL' : HasDerivAt (logFactor PowerExtension.real Real.log a b c d 0 g p) (2*(b*p)/x) x := by
    apply hL.congr_deriv
    rw [show 2*b*p*g*x / quadratic 0 g x = (b*p)*(2*g*x / quadratic 0 g x) by ring,
      homogeneous_quotient hg hx]
    ring
  exact homogeneous_resonant PowerDerivativeLaws.real hQ hx hn hL' (by
    simpa only [one_div] using Real.hasDerivAt_log hx)

/-- Q0: the homogeneous quadratic, away from resonance. -/
theorem rubiExtension03_04Homogeneous_holds_complex
    (a b c d g p r x : ℂ) (m : ℤ) (hg : g ≠ 0) (hx : x ≠ 0)
    (hn : (m : ℂ)+1+2*r ≠ 0)
    (hQ : PowerExtension.complex.powDefined (quadratic 0 g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic 0 g x) p)
    (hW : logArgument PowerExtension.complex c d 0 g p x ∈ Complex.slitPlane) :
  let L := logFactor PowerExtension.complex Complex.log a b c d 0 g p
  HasDerivAt (fun t => weight PowerExtension.complex 0 g (r) (m+1) t *
      (L t - 2*(b*p)/((m : ℂ)+1+2*r))/((m : ℂ)+1+2*r))
      (weight PowerExtension.complex 0 g r m x * L x) x := by
  dsimp
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.complex hD
    (Complex.slitPlane_ne_zero hW) (Complex.hasDerivAt_log hW)
  have hL' : HasDerivAt (logFactor PowerExtension.complex Complex.log a b c d 0 g p) (2*(b*p)/x) x := by
    apply hL.congr_deriv
    rw [show 2*b*p*g*x / quadratic 0 g x = (b*p)*(2*g*x / quadratic 0 g x) by ring,
      homogeneous_quotient hg hx]
    ring
  exact homogeneous_nonresonant PowerDerivativeLaws.complex hQ hx hn hL'

/-- Q0: the homogeneous quadratic, at resonance. -/
theorem rubi_extension_03_04_homogeneous_resonant_holds_complex
    (a b c d g p r σ x : ℂ) (m : ℤ) (hg : g ≠ 0) (hx : x ≠ 0)
    (hn : (m : ℂ)+1+2*r = 0) (hσ : σ*x ∈ Complex.slitPlane)
    (hQ : PowerExtension.complex.powDefined (quadratic 0 g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic 0 g x) p)
    (hW : logArgument PowerExtension.complex c d 0 g p x ∈ Complex.slitPlane) :
  let L := logFactor PowerExtension.complex Complex.log a b c d 0 g p
  let l := fun t => Complex.log (σ*t)
  HasDerivAt (fun t => weight PowerExtension.complex 0 g (r) (m+1) t *
      (L t*l t - b*p*(l t)^2))
      (weight PowerExtension.complex 0 g r m x * L x) x := by
  dsimp
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.complex hD
    (Complex.slitPlane_ne_zero hW) (Complex.hasDerivAt_log hW)
  have hL' : HasDerivAt (logFactor PowerExtension.complex Complex.log a b c d 0 g p) (2*(b*p)/x) x := by
    apply hL.congr_deriv
    rw [show 2*b*p*g*x / quadratic 0 g x = (b*p)*(2*g*x / quadratic 0 g x) by ring,
      homogeneous_quotient hg hx]
    ring
  have hσ0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hσ)
  have hh := (Complex.hasDerivAt_log hσ).comp x ((hasDerivAt_id' x).const_mul σ)
  exact homogeneous_resonant PowerDerivativeLaws.complex hQ hx hn hL' (hh.congr_deriv (by field_simp))

/-- Q4, even monomial base on the positive quadratic. The original logarithm supplies the constant and phase. -/
theorem rubi_extension_03_04_arcsinh_base_holds_real
    (a b c d f g p x : ℝ) (hf : 0 < f) (hg : 0 < g)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x) :
  let A := fun t => Real.arsinh (Real.sqrt g/Real.sqrt f*t)
  let Z := fun t => -Real.exp (-2*A t)
  let L := logFactor PowerExtension.real Real.log a b c d f g p
  HasDerivAt (fun t => (A t*(L t-2*(b*p)*Real.log (1-Z t)) - (b*p)*(A t)^2 +
    b*p*Heads.realPolyLog 2 (Z t))/Real.sqrt g)
    (L x/Real.sqrt (quadratic f g x)) x := by
  dsimp only
  let v := Real.sqrt g
  let r := Real.sqrt f
  let w := v/r*x
  let s := Real.sqrt (quadratic f g x)
  let A := fun t => Real.arsinh (v/r*t)
  let Z := fun t => -Real.exp (-2*A t)
  let L := logFactor PowerExtension.real Real.log a b c d f g p
  have hv : v ≠ 0 := (Real.sqrt_pos.2 hg).ne'
  have hr : 0 < r := Real.sqrt_pos.2 hf
  have hvs : v^2 = g := Real.sq_sqrt hg.le
  have hrs : r^2 = f := Real.sq_sqrt hf.le
  have hQ : 0 < quadratic f g x := by unfold quadratic; positivity
  have hs : s ≠ 0 := (Real.sqrt_pos.2 hQ).ne'
  have hss : s^2 = quadratic f g x := Real.sq_sqrt hQ.le
  have he : 1+w^2 = quadratic f g x/f := by
    simp only [w, mul_pow, div_pow, hvs, hrs, quadratic]
    field_simp
  have hs' : Real.sqrt (1+w^2) = s/r := by rw [he, Real.sqrt_div hQ.le]
  have hA : HasDerivAt A (v*s⁻¹) x := by
    have h := (Real.hasDerivAt_arsinh w).comp x ((hasDerivAt_id' x).const_mul (v/r))
    rw [hs'] at h
    exact h.congr_deriv (by field_simp)
  have hZ : HasDerivAt Z (-2*(v*s⁻¹)*Z x) x := by
    have h := ((Real.hasDerivAt_exp (-2*A x)).comp x (hA.const_mul (-2))).neg
    exact h.congr_deriv (by dsimp [Z]; ring)
  have hZn : Z x < 0 := neg_neg_of_pos (Real.exp_pos _)
  have hZ1 : Z x < 1 := hZn.trans one_pos
  have h1 : 0 < 1-Z x := sub_pos.mpr hZ1
  have hJ := (Real.hasDerivAt_log h1.ne').comp x (hZ.neg.const_add 1)
  have hLi := (Heads.hasDerivAt_realPolyLog 2 hZ1 hZn.ne).comp x hZ
  rw [show (2:ℝ)-1=1 by norm_num, Heads.realPolyLog_one hZ1] at hLi
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.real hD hW.ne' (Real.hasDerivAt_log hW.ne')
  have hE : Real.exp (-2*A x) = (Real.sqrt (1+w^2)-w)^2 := by
    rw [show -2*A x = -A x + -A x by ring, Real.exp_add, ← Real.arsinh_neg]
    simp only [A, ← show v/r*x = w from rfl, Real.exp_arsinh, neg_sq]
    change (-w + √(1+w^2)) * (-w + √(1+w^2)) = _
    ring
  have hz : Z x = -((s-v*x)/r)^2 := by
    change -Real.exp (-2*A x) = _
    rw [hE, hs']; congr 2; dsimp [w]; ring
  have hratio : 2*Z x/(1-Z x) = v*x/s-1 := by
    apply (div_eq_iff h1.ne').2
    rw [hz]
    field_simp
    have heq : s^2 = r^2+v^2*x^2 := by rw [hrs,hvs,hss]; rfl
    linear_combination (v*x-s)*heq
  have hJ' : HasDerivAt (fun t => Real.log (1-Z t)) ((v*s⁻¹)*(v*x/s-1)) x := by
    apply hJ.congr_deriv
    change (1-Z x)⁻¹ * -(-2*(v*s⁻¹)*Z x) = _
    rw [← hratio]; ring
  have hB : HasDerivAt (fun t => L t - 2*(b*p)*Real.log (1-Z t)) (v*s⁻¹*(2*(b*p))) x := by
    apply (hL.sub (hJ'.const_mul (2*(b*p)))).congr_deriv
    rw [← hss, ← hvs]; field_simp; ring
  have hLi' : HasDerivAt (fun t => 2*(b*p)*Heads.realPolyLog 2 (Z t))
      (2*v*s⁻¹*(L x-(L x-2*(b*p)*Real.log (1-Z x)))) x := by
    apply (hLi.const_mul (2*(b*p))).congr_deriv
    field_simp [hZn.ne]
    ring
  have h := (arcsinh_primitive hv hA hB hLi').congr_deriv (show s⁻¹ * L x = L x/s by ring)
  convert h using 1
  funext t
  change (A t*(L t-2*(b*p)*Real.log (1-Z t)) - b*p*(A t)^2 + b*p*Heads.realPolyLog 2 (Z t))/v =
    (A t*(L t-2*(b*p)*Real.log (1-Z t)) - b*p*(A t)^2 + (2*(b*p)*Heads.realPolyLog 2 (Z t))/2)/v
  ring

/-- Q4, even monomial base, in the actual principal root. Either sign of `v` may be used.
If the normalized root agrees with `sqrt Q/r`, `Log T` is `ArcSinh[v*x/r]`. -/
theorem rubi_extension_03_04_euler_base_holds_complex
    (a b c d r v p x : ℂ) (hr : r ≠ 0) (hv : v ≠ 0)
    (hQ : quadratic (r^2) (v^2) x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d * quadratic (r^2) (v^2) x) p)
    (hW : logArgument PowerExtension.complex c d (r^2) (v^2) p x ∈ Complex.slitPlane) :
  let S := fun t => ComplexFunctions.sqrt (quadratic (r^2) (v^2) t)
  let T := fun t => (S t+v*t)/r
  let Z := fun t => -((S t-v*t)/r)^2
  let A := fun t => Complex.log (T t)
  let L := logFactor PowerExtension.complex Complex.log a b c d (r^2) (v^2) p
  T x ∈ Complex.slitPlane → Z x ∈ Heads.polyLogPlane →
  HasDerivAt (fun t => (A t*(L t-2*(b*p)*Complex.log (1-Z t)) - (b*p)*(A t)^2 +
    b*p*Heads.complexPolyLog 2 (Z t))/v) (L x/S x) x := by
  dsimp only
  intro ht hz
  let S := fun t => ComplexFunctions.sqrt (quadratic (r^2) (v^2) t)
  let T := fun t => (S t+v*t)/r
  let U := fun t => (S t-v*t)/r
  let Z := fun t => -(U t)^2
  let A := fun t => Complex.log (T t)
  let L := logFactor PowerExtension.complex Complex.log a b c d (r^2) (v^2) p
  change T x ∈ Complex.slitPlane at ht
  change Z x ∈ Heads.polyLogPlane at hz
  have hdQ : FieldInterpretation.complex.rootDefined (quadratic (r^2) (v^2) x) 2 :=
    ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl hQ⟩
  have hs2 : (S x)^2 = r^2+v^2*x^2 := InverseFunctionDerivativeLaws.complex.root_sq _ hdQ
  have hs : S x ≠ 0 := by
    intro h
    have hh := Complex.slitPlane_ne_zero hQ
    apply hh
    change r^2+v^2*x^2 = 0
    rw [← hs2, h, zero_pow (by decide)]
  have hS : HasDerivAt S (v^2*x/S x) x := by
    have h := (InverseFunctionDerivativeLaws.complex.root _ hdQ (Complex.slitPlane_ne_zero hQ)).comp x
      (quadratic_derivative (r^2) (v^2) x)
    exact h.congr_deriv (by change (2⁻¹ * (S x)⁻¹) * (2*(v^2)*x) = _; ring)
  have hT : HasDerivAt T (v*(S x)⁻¹*T x) x := by
    refine (((hS.add ((hasDerivAt_id' x).const_mul v))).div_const r).congr_deriv ?_
    dsimp [T]; field_simp; ring
  have hU : HasDerivAt U (-(v*(S x)⁻¹)*U x) x := by
    refine (((hS.sub ((hasDerivAt_id' x).const_mul v))).div_const r).congr_deriv ?_
    dsimp [U]; field_simp; ring
  have hTu : T x*U x = 1 := by
    dsimp [T,U]; field_simp
    linear_combination hs2
  have hu : U x ≠ 0 := by intro he; simp [he] at hTu
  have hzn : Z x ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 hu)
  have hZ : HasDerivAt Z (-2*(v*(S x)⁻¹)*Z x) x := by
    refine (hU.pow 2).neg.congr_deriv ?_
    dsimp [Z]; ring
  have hA : HasDerivAt A (v*(S x)⁻¹) x := by
    apply ((Complex.hasDerivAt_log ht).comp x hT).congr_deriv
    field_simp [Complex.slitPlane_ne_zero ht]
  have h1 : 1-Z x ∈ Complex.slitPlane := by
    rcases hz with h | h
    · exact .inr (by simpa using h)
    · exact .inl (by simp; linarith)
  have hJ := (Complex.hasDerivAt_log h1).comp x (hZ.neg.const_add 1)
  have hLi := (Heads.hasDerivAt_complexPolyLog 2 hz hzn).comp x hZ
  rw [show (2:ℂ)-1=1 by norm_num, Heads.complexPolyLog_one hz] at hLi
  have hL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.complex hD
    (Complex.slitPlane_ne_zero hW) (Complex.hasDerivAt_log hW)
  have hratio : 2*Z x/(1-Z x) = v*x/S x-1 := by
    apply (div_eq_iff (Complex.slitPlane_ne_zero h1)).2
    dsimp [Z,U]; field_simp
    linear_combination (v*x-S x)*hs2
  have hJ' : HasDerivAt (fun t => Complex.log (1-Z t)) ((v*(S x)⁻¹)*(v*x/S x-1)) x := by
    apply hJ.congr_deriv
    change (1-Z x)⁻¹ * -(-2*(v*(S x)⁻¹)*Z x) = _
    rw [← hratio]; ring
  have hB : HasDerivAt (fun t => L t - 2*(b*p)*Complex.log (1-Z t)) (v*(S x)⁻¹*(2*(b*p))) x := by
    apply (hL.sub (hJ'.const_mul (2*(b*p)))).congr_deriv
    change 2*b*p*(v^2)*x/(r^2+v^2*x^2) - 2*(b*p)*(v*(S x)⁻¹*(v*x/S x-1)) = _
    rw [← hs2]; field_simp; ring
  have hLi' : HasDerivAt (fun t => 2*(b*p)*Heads.complexPolyLog 2 (Z t))
      (2*v*(S x)⁻¹*(L x-(L x-2*(b*p)*Complex.log (1-Z x)))) x := by
    apply (hLi.const_mul (2*(b*p))).congr_deriv
    field_simp [hzn]
    ring
  have h := (arcsinh_primitive hv hA hB hLi').congr_deriv (show (S x)⁻¹ * L x = L x/S x by ring)
  convert h using 1
  funext t
  change (A t*(L t-2*(b*p)*Complex.log (1-Z t)) - b*p*(A t)^2 + b*p*Heads.complexPolyLog 2 (Z t))/v =
    (A t*(L t-2*(b*p)*Complex.log (1-Z t)) - b*p*(A t)^2 + (2*(b*p)*Heads.complexPolyLog 2 (Z t))/2)/v
  ring

/-- Q4, reciprocal monomial base for positive constant term. `ArcTanh` uses the
reciprocal argument when the quadratic opens upward. Both dilogarithms have real arguments below 1. -/
theorem rubi_extension_03_04_arctanh_base_holds_real
    (a b c d f g p x : ℝ) (hf : 0 < f) (hg : g ≠ 0) (hx : x ≠ 0)
    (hQ : 0 < quadratic f g x)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x) :
  let r := Real.sqrt f
  let Y := fun t => Real.sqrt (quadratic f g t)/r
  let A := fun t => Real.artanh (if 0 < g then (Y t)⁻¹ else Y t)
  let L := logFactor PowerExtension.real Real.log a b c d f g p
  HasDerivAt (fun t => (-(L t-2*b*p*Real.log (Y t))*A t - b*p*(
    Heads.realPolyLog 2 (1-Y t) + Real.log (Y t)*Real.log (1+Y t) + Heads.realPolyLog 2 (-Y t)))/r)
    (L x/(x*Real.sqrt (quadratic f g x))) x := by
  dsimp only
  let r := Real.sqrt f
  let S := fun t => Real.sqrt (quadratic f g t)
  let Y := fun t => S t/r
  let A := fun t => Real.artanh (if 0 < g then (Y t)⁻¹ else Y t)
  let L := logFactor PowerExtension.real Real.log a b c d f g p
  let u := g*x/(r*S x)
  let q := r/(x*S x)
  have hr : 0 < r := Real.sqrt_pos.2 hf
  have hr2 : r^2 = f := Real.sq_sqrt hf.le
  have hs : 0 < S x := Real.sqrt_pos.2 hQ
  have hs2 : (S x)^2 = f+g*x^2 := Real.sq_sqrt hQ.le
  have hy : 0 < Y x := div_pos hs hr
  have dY : HasDerivAt Y u x := by
    have h := ((Real.hasDerivAt_sqrt hQ.ne').comp x (quadratic_derivative f g x)).div_const r
    exact h.congr_deriv (by change (1/(2*S x))*(2*g*x)/r = _; dsimp [u]; ring)
  have hgap : 1-(Y x)^2 = -g*x^2/r^2 := by
    dsimp [Y]; rw [div_pow, hs2, ← hr2]; field_simp; ring
  have hgap0 : 1-(Y x)^2 ≠ 0 := by rw [hgap]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 hg) (pow_ne_zero _ hx)) (pow_ne_zero _ hr.ne')
  have dA : HasDerivAt A (-q) x := by
    have eq : u/(1-(Y x)^2) = -q := by
      rw [hgap]; dsimp [u,q]; field_simp
    by_cases h : 0 < g
    · have hh : 1 < Y x := by
        have e : 1-(Y x)^2 < 0 := hgap ▸ (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos h)
          (sq_pos_of_ne_zero hx)) (sq_pos_of_pos hr))
        nlinarith
      have h1 := OSR.Toolkit.hasDerivAt_artanh_inv_and_ne_zero dY hy.ne'
        (show -1 < (Y x)⁻¹ by linarith [inv_pos.2 hy]) (inv_lt_one_of_one_lt₀ hh)
      simpa only [A, ite_eq_left h, eq] using h1.2
    · have hh : Y x < 1 := by
        have e : 0 < 1-(Y x)^2 := by rw [hgap]; exact div_pos (mul_pos (neg_pos.2 (lt_of_le_of_ne (le_of_not_gt h) hg)) (sq_pos_of_ne_zero hx)) (sq_pos_of_pos hr)
        nlinarith
      have h1 := (OSR.Toolkit.hasDerivAt_artanh_of_mem (show -1 < Y x by linarith) hh).comp x dY
      change HasDerivAt (fun t => Real.artanh (Y t)) ((1-(Y x)^2)⁻¹*u) x at h1
      rw [show (1-(Y x)^2)⁻¹*u = -q by rw [inv_mul_eq_div, eq]] at h1
      simpa only [A, ite_eq_right h] using h1
  have dJ := (Real.hasDerivAt_log hy.ne').comp x dY
  have dL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.real hD hW.ne' (Real.hasDerivAt_log hW.ne')
  have dB : HasDerivAt (fun t => L t-2*b*p*Real.log (Y t)) 0 x := by
    apply (dL.sub (dJ.const_mul (2*b*p))).congr_deriv
    change 2*b*p*g*x/quadratic f g x - 2*b*p*((Y x)⁻¹*u) = _
    rw [show quadratic f g x = (S x)^2 from hs2.symm]
    dsimp [Y,u]; field_simp; ring
  have hminus : 1-Y x < 1 := by linarith
  have hminus0 : 1-Y x ≠ 0 := by intro h; apply hgap0; nlinarith
  have hplus : -Y x < 1 := by linarith
  have dLm := (Heads.hasDerivAt_realPolyLog 2 hminus hminus0).comp x (dY.neg.const_add 1)
  rw [show (2:ℝ)-1=1 by norm_num, Heads.realPolyLog_one hminus, show 1-(1-Y x)=Y x by ring] at dLm
  have dLp := (Heads.hasDerivAt_realPolyLog 2 hplus (neg_ne_zero.2 hy.ne')).comp x dY.neg
  rw [show (2:ℝ)-1=1 by norm_num, Heads.realPolyLog_one hplus, sub_neg_eq_add] at dLp
  have dJp := (Real.hasDerivAt_log (by linarith : 1+Y x ≠ 0)).comp x (dY.const_add 1)
  have dG : HasDerivAt (fun t => Heads.realPolyLog 2 (1-Y t) + Real.log (Y t)*Real.log (1+Y t) +
      Heads.realPolyLog 2 (-Y t)) (-(2*Real.log (Y x)*q)) x := by
    apply ((dLm.add (dJ.mul dJp)).add dLp).congr_deriv
    simp only [Function.comp_apply, Pi.neg_apply]
    have h1 : 1+Y x ≠ 0 := by linarith
    have e : (1-Y x)*(1+Y x) = -g*x^2/r^2 := by rw [← hgap]; ring
    have eq : u/((1-Y x)*(1+Y x)) = -q := by rw [e]; dsimp [u,q]; field_simp
    calc
      _ = 2*Real.log (Y x)*(u/((1-Y x)*(1+Y x))) := by field_simp; ring
      _ = _ := by rw [eq]; ring
  have hh := (((dB.neg.mul dA).sub (dG.const_mul (b*p))).div_const r)
  apply hh.congr_deriv
  change (-(0:ℝ)*A x + -(L x-2*b*p*Real.log (Y x))*(-q) -
    b*p* (-(2*Real.log (Y x)*q)))/r = _
  dsimp [q]; field_simp; ring

/-- Q4, reciprocal monomial base over the complex numbers. A sign of `r` is chosen
so that `sqrt Q/r` is off the log cut. The reciprocal inverse-hyperbolic chart is
available when the direct argument meets the cut of `ArcTanh`. -/
theorem rubi_extension_03_04_arctanh_base_holds_complex
    (a b c d r g p x : ℂ) (recip : Bool) (hr : r ≠ 0) (hg : g ≠ 0) (hx : x ≠ 0)
    (hQ : quadratic (r^2) g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d * quadratic (r^2) g x) p)
    (hW : logArgument PowerExtension.complex c d (r^2) g p x ∈ Complex.slitPlane) :
  let Y := fun t => ComplexFunctions.sqrt (quadratic (r^2) g t)/r
  let w := fun t => if recip then (Y t)⁻¹ else Y t
  let A := fun t => ComplexFunctions.arctanh (w t)
  let L := logFactor PowerExtension.complex Complex.log a b c d (r^2) g p
  Y x ∈ Complex.slitPlane → FieldInterpretation.complex.fnDefined .arctanh (w x) →
  HasDerivAt (fun t => (-(L t-2*b*p*Complex.log (Y t))*A t - b*p*(
    Heads.complexPolyLog 2 (1-Y t) + Complex.log (Y t)*Complex.log (1+Y t) +
      Heads.complexPolyLog 2 (-Y t)))/r)
    (L x/(x*ComplexFunctions.sqrt (quadratic (r^2) g x))) x := by
  dsimp only
  intro hy ha
  let S := fun t => ComplexFunctions.sqrt (quadratic (r^2) g t)
  let Y := fun t => S t/r
  let A := fun t => ComplexFunctions.arctanh (if recip then (Y t)⁻¹ else Y t)
  let L := logFactor PowerExtension.complex Complex.log a b c d (r^2) g p
  let u := g*x/(r*S x)
  let q := r/(x*S x)
  change Y x ∈ Complex.slitPlane at hy
  change FieldInterpretation.complex.fnDefined .arctanh (if recip then (Y x)⁻¹ else Y x) at ha
  have hy0 := Complex.slitPlane_ne_zero hy
  have hs : S x ≠ 0 := by intro e; apply hy0; simp [Y,e]
  have hdQ : FieldInterpretation.complex.rootDefined (quadratic (r^2) g x) 2 :=
    ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl hQ⟩
  have hs2 : (S x)^2 = r^2+g*x^2 := InverseFunctionDerivativeLaws.complex.root_sq _ hdQ
  have dY : HasDerivAt Y u x := by
    have h := ((InverseFunctionDerivativeLaws.complex.root _ hdQ (Complex.slitPlane_ne_zero hQ)).comp x
      (quadratic_derivative (r^2) g x)).div_const r
    exact h.congr_deriv (by change (2⁻¹*(S x)⁻¹)*(2*g*x)/r = _; dsimp [u]; ring)
  have hgap : 1-(Y x)^2 = -g*x^2/r^2 := by
    dsimp [Y]; rw [div_pow, hs2]; field_simp; ring
  have hgap0 : 1-(Y x)^2 ≠ 0 := by rw [hgap]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 hg) (pow_ne_zero _ hx)) (pow_ne_zero _ hr)
  have dA : HasDerivAt A (-q) x := by
    have eq : u/(1-(Y x)^2) = -q := by
      rw [hgap]; dsimp [u,q]; field_simp
    cases recip
    · have hf := InverseFunctionDerivativeLaws.complex.arctanh _ ha
      have h := hf.comp x dY
      exact h.congr_deriv (by change (1-(Y x)^2)⁻¹*u = _; rw [inv_mul_eq_div, eq])
    · have hf := InverseFunctionDerivativeLaws.complex.arctanh _ ha
      have h := hf.comp x (dY.inv hy0)
      refine h.congr_deriv ?_
      change (1-(Y x)⁻¹^2)⁻¹*(-u/(Y x)^2) = _
      rw [← eq]
      have hz : 1-(Y x)⁻¹^2 ≠ 0 := InverseFunctionDerivativeLaws.complex.arctanh_ne _ ha
      rw [inv_pow] at hz ⊢
      field_simp [hy0, hgap0, show (Y x)^2 - 1 ≠ 0 from sub_ne_zero.2 (Ne.symm (sub_ne_zero.1 hgap0))]
      ring
  have dJ := (Complex.hasDerivAt_log hy).comp x dY
  have dL := factor_derivative (a := a) (b := b) PowerDerivativeLaws.complex hD (Complex.slitPlane_ne_zero hW) (Complex.hasDerivAt_log hW)
  have dB : HasDerivAt (fun t => L t-2*b*p*Complex.log (Y t)) 0 x := by
    apply (dL.sub (dJ.const_mul (2*b*p))).congr_deriv
    change 2*b*p*g*x/quadratic (r^2) g x - 2*b*p*((Y x)⁻¹*u) = _
    rw [show quadratic (r^2) g x = (S x)^2 from hs2.symm]
    dsimp [Y,u]; field_simp; ring
  have hminus : 1-Y x ∈ Heads.polyLogPlane := by
    rcases hy with h | h
    · exact .inr (by simp; linarith)
    · exact .inl (by simpa using h)
  have hminus0 : 1-Y x ≠ 0 := by
    intro h
    have hh : Y x = 1 := (sub_eq_zero.1 h).symm
    apply hgap0
    rw [hh]; norm_num
  have hplus : -Y x ∈ Heads.polyLogPlane := by
    rcases hy with h | h
    · exact .inr (by simp; linarith)
    · exact .inl (by simpa using h)
  have hsum : 1+Y x ∈ Complex.slitPlane := by
    rcases hy with h | h
    · exact .inl (by simp; linarith)
    · exact .inr (by simpa using h)
  have dLm := (Heads.hasDerivAt_complexPolyLog 2 hminus hminus0).comp x (dY.neg.const_add 1)
  rw [show (2:ℂ)-1=1 by norm_num, Heads.complexPolyLog_one hminus, show 1-(1-Y x)=Y x by ring] at dLm
  have dLp := (Heads.hasDerivAt_complexPolyLog 2 hplus (neg_ne_zero.2 hy0)).comp x dY.neg
  rw [show (2:ℂ)-1=1 by norm_num, Heads.complexPolyLog_one hplus, sub_neg_eq_add] at dLp
  have dJp := (Complex.hasDerivAt_log hsum).comp x (dY.const_add 1)
  have dG : HasDerivAt (fun t => Heads.complexPolyLog 2 (1-Y t) + Complex.log (Y t)*Complex.log (1+Y t) +
      Heads.complexPolyLog 2 (-Y t)) (-(2*Complex.log (Y x)*q)) x := by
    apply ((dLm.add (dJ.mul dJp)).add dLp).congr_deriv
    simp only [Function.comp_apply, Pi.neg_apply]
    have h1 := Complex.slitPlane_ne_zero hsum
    have e : (1-Y x)*(1+Y x) = -g*x^2/r^2 := by rw [← hgap]; ring
    have eq : u/((1-Y x)*(1+Y x)) = -q := by rw [e]; dsimp [u,q]; field_simp
    calc
      _ = 2*Complex.log (Y x)*(u/((1-Y x)*(1+Y x))) := by field_simp; ring
      _ = _ := by rw [eq]; ring
  have hh := (((dB.neg.mul dA).sub (dG.const_mul (b*p))).div_const r)
  apply hh.congr_deriv
  change (-(0:ℂ)*A x + -(L x-2*b*p*Complex.log (Y x))*(-q) -
    b*p* (-(2*Complex.log (Y x)*q)))/r = L x/(x*S x)
  dsimp [q]; field_simp; ring

/-- Logarithmic differentiation of the actual real source argument. -/
theorem hasDerivAt_logFactor_real {a b c d f g p x : ℝ}
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x) :
    HasDerivAt (logFactor PowerExtension.real Real.log a b c d f g p)
      (2*b*p*g*x/quadratic f g x) x :=
  factor_derivative PowerDerivativeLaws.real hD hW.ne' (Real.hasDerivAt_log hW.ne')

/-- Logarithmic differentiation of the actual complex source argument. -/
theorem hasDerivAt_logFactor_complex {a b c d f g p x : ℂ}
    (hD : PowerExtension.complex.powDefined (d * quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane) :
    HasDerivAt (logFactor PowerExtension.complex Complex.log a b c d f g p)
      (2*b*p*g*x/quadratic f g x) x :=
  factor_derivative PowerDerivativeLaws.complex hD (Complex.slitPlane_ne_zero hW) (Complex.hasDerivAt_log hW)

/-- The proportional coefficient guard used by the written rules. -/
theorem aligned_binomials {K : Type} [Field K] {f g u v : K}
    (h : u*g - v*f = 0) (hQ : f ≠ 0 ∨ g ≠ 0) :
    ∃ d : K, ∀ x : K, u + v*x^2 = d*quadratic f g x := by
  rcases hQ with hf | hg
  · refine ⟨u/f, fun x => ?_⟩
    unfold quadratic
    field_simp
    linear_combination -x^2 * h
  · refine ⟨v/g, fun x => ?_⟩
    unfold quadratic
    field_simp
    linear_combination h

/-- Q3 on the quadratic with constant term 4, in the original variable. -/
theorem worked52503_real (a b c d g p x : ℝ) (hg : g ≠ 0)
    (hQ : 0 < quadratic 4 g x)
    (hD : PowerExtension.real.powDefined (d * quadratic 4 g x) p)
    (hW : 0 < logArgument PowerExtension.real c d 4 g p x) :
    let L := logFactor PowerExtension.real Real.log a b c d 4 g p
    HasDerivAt (fun t => Real.sqrt (quadratic 4 g t) / g * (L t - 2*b*p))
      (x * L x / Real.sqrt (quadratic 4 g x)) x := by
  let L := logFactor PowerExtension.real Real.log a b c d 4 g p
  have h := rubiExtension03_04FirstXOrder_holds_real a b c d 4 g p (-(1/2)) x
    (mul_ne_zero hg (by norm_num)) (.inl hQ) hD hW
  change HasDerivAt (fun t => Real.sqrt (quadratic 4 g t) / g * (L t - 2*b*p)) _ x
  convert h using 1
  · funext t
    change Real.sqrt (quadratic 4 g t) / g * (L t - 2*b*p) =
      (quadratic 4 g t)^(-(1/2 : ℝ)+1) * (L t-b*p/(-(1/2)+1))/(2*g*(-(1/2)+1))
    rw [Real.sqrt_eq_rpow, show -(1/2 : ℝ)+1 = 1/2 by norm_num]
    ring
  · simp only [weight, zpow_one, PowerExtension.real, Real.sqrt_eq_rpow, Real.rpow_neg hQ.le]
    ring

end OSR.RubiExtension.Logarithms
