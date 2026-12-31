module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.RubiExtension.Chapter03.Section03_04.ExteriorQuadraticComplex
import OSR.Toolkit.ComplexSquareRoots

@[expose] public noncomputable section

/-! # Specializations in the source variable -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

private theorem complex_log_unit_power (d f g x : ℂ) :
    logFactor PowerExtension.complex Complex.log 0 1 1 d f g 1 x =
      Complex.log (d*quadratic f g x) := by
  simp [logFactor, logArgument, PowerExtension.complex]

/-- The two signs of the log argument for rows 52465 and 52466 are `d=±1`.
The negative sign is certified off the cut, not on the real boundary. -/
theorem positive_even_log_sign_example (d x : ℂ)
    (hQ : 1+x^2 ∈ Complex.slitPlane) (hW : d*(1+x^2) ∈ Complex.slitPlane) :
    let L := fun t : ℂ => Complex.log (d*(1+t^2))
    let A := fun t : ℂ => ComplexFunctions.arcsinh t
    let Z := fun t => -Complex.exp (-2*A t)
    HasDerivAt (fun t => A t*(L t-2*Complex.log (1-Z t))-(A t)^2+Heads.complexPolyLog 2 (Z t))
      (L x/ComplexFunctions.sqrt (1+x^2)) x := by
  have hD : PowerExtension.complex.powDefined (d*quadratic 1 1 x) 1 := .inl (by simpa [quadratic] using hW)
  have hW' : logArgument PowerExtension.complex 1 d 1 1 1 x ∈ Complex.slitPlane := by
    simpa [logArgument, quadratic, PowerExtension.complex] using hW
  have h := rubiExtension03_04ArcsinhBasePositiveQuadratic_holds_complex 0 1 1 d 1 x 1 1 zero_lt_one zero_lt_one
    (by simpa [quadratic] using hQ) hD hW'
  dsimp only at h ⊢
  simpa [quadratic, complex_log_unit_power, OSR.Toolkit.complex_sqrt_one] using h

/-- The two exterior signs for rows 52471 and 52472 are `d=−1,1`.
Again the two cuts are tested separately. -/
theorem negative_even_log_sign_example (d x : ℂ)
    (hQ : -1-x^2 ∈ Complex.slitPlane) (hW : d*(-1-x^2) ∈ Complex.slitPlane) :
    let L := fun t : ℂ => Complex.log (d*(-1-t^2))
    let A := fun t => ComplexFunctions.arcsinh (ComplexFunctions.sqrt (-1-t^2))
    let Z := fun t => Complex.exp (-2*A t)
    HasDerivAt (fun t => t/ComplexFunctions.sqrt (-(t^2)) *
      (A t*(L t-2*Complex.log (1-Z t))-(A t)^2+Heads.complexPolyLog 2 (Z t)))
      (L x/ComplexFunctions.sqrt (-1-x^2)) x := by
  have hD : PowerExtension.complex.powDefined (d*quadratic (-1) (-1) x) 1 :=
    .inl (by simpa [quadratic, sub_eq_add_neg] using hW)
  have hW' : logArgument PowerExtension.complex 1 d (-1) (-1) 1 x ∈ Complex.slitPlane := by
    simpa [logArgument, quadratic, PowerExtension.complex, sub_eq_add_neg] using hW
  have h := rubi_extension_03_04_exterior_arcsinh_quadratic_holds_complex 0 1 1 d (-1) 1 x (-1)
    (by norm_num) (by simpa [quadratic, sub_eq_add_neg] using hQ) (by simpa using hD) (by simpa using hW')
  dsimp only at h ⊢
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg] at h
  simpa [quadratic, complex_log_unit_power, OSR.Toolkit.complex_sqrt_one, sub_eq_add_neg] using h

/-- The four written source shapes have a common ordinary complex test
point. In particular, the two negative logarithms are tested off the cut. -/
theorem even_log_signs_regular_example :
    let x : ℂ := 1+Complex.I
    let qPos : ℂ → ℂ := fun t => 1+t^2
    let qNeg : ℂ → ℂ := fun t => -1-t^2
    (∃ F : ℂ → ℂ, HasDerivAt F (Complex.log (qPos x)/ComplexFunctions.sqrt (qPos x)) x) ∧
    (∃ F : ℂ → ℂ, HasDerivAt F (Complex.log (qNeg x)/ComplexFunctions.sqrt (qPos x)) x) ∧
    (∃ F : ℂ → ℂ, HasDerivAt F (Complex.log (qPos x)/ComplexFunctions.sqrt (qNeg x)) x) ∧
    (∃ F : ℂ → ℂ, HasDerivAt F (Complex.log (qNeg x)/ComplexFunctions.sqrt (qNeg x)) x) := by
  dsimp only
  let x := (1 : ℂ)+Complex.I
  have hp : 1+x^2 ∈ Complex.slitPlane := by
    right
    norm_num [x, pow_two, Complex.mul_im]
  have hm : -1-x^2 ∈ Complex.slitPlane := by
    right
    norm_num [x, pow_two, Complex.mul_im]
  have hneg (t : ℂ) : (-1 : ℂ)*(1+t^2) = -1-t^2 := by ring
  have hpos (t : ℂ) : (-1 : ℂ)*(-1-t^2) = 1+t^2 := by ring
  have d₁ := positive_even_log_sign_example 1 x hp (by simpa only [one_mul] using hp)
  have d₂ := positive_even_log_sign_example (-1) x hp (by rwa [hneg])
  have d₃ := negative_even_log_sign_example (-1) x hm (by rwa [hpos])
  have d₄ := negative_even_log_sign_example 1 x hm (by simpa only [one_mul] using hm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨_, by simpa only [one_mul] using d₁⟩
  · exact ⟨_, by simpa only [hneg] using d₂⟩
  · exact ⟨_, by simpa only [hpos] using d₃⟩
  · exact ⟨_, by simpa only [one_mul] using d₄⟩

/-- Row 52503, differentiated directly over the complex source domain. -/
theorem worked52503_complex (a b c d g p x : ℂ) (hg : g ≠ 0)
    (hQ : quadratic 4 g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d * quadratic 4 g x) p)
    (hW : logArgument PowerExtension.complex c d 4 g p x ∈ Complex.slitPlane) :
    let L := logFactor PowerExtension.complex Complex.log a b c d 4 g p
    HasDerivAt (fun t => ComplexFunctions.sqrt (quadratic 4 g t) / g * (L t - 2*b*p))
      (x * L x / ComplexFunctions.sqrt (quadratic 4 g x)) x := by
  let L := logFactor PowerExtension.complex Complex.log a b c d 4 g p
  have h := rubiExtension03_04FirstXOrder_holds_complex a b c d 4 g p (-(1/2)) x
    (mul_ne_zero hg (by norm_num)) (.inl hQ) hD hW
  change HasDerivAt (fun t => ComplexFunctions.sqrt (quadratic 4 g t) / g * (L t - 2*b*p)) _ x
  convert h using 1
  · funext t
    change (quadratic 4 g t)^(2⁻¹ : ℂ) / g * (L t - 2*b*p) =
      (quadratic 4 g t)^(-(1/2 : ℂ)+1) * (L t-b*p/(-(1/2)+1))/(2*g*(-(1/2)+1))
    rw [show -(1/2 : ℂ)+1 = 2⁻¹ by norm_num]
    ring
  · simp only [weight, zpow_one, PowerExtension.complex, ComplexFunctions.sqrt, Complex.cpow_neg, one_div]
    ring

/-- Rows 52467 and 52481 have the same circular integrand. This is the
complex version, on the slit plane of the written square root and log. -/
theorem worked_circular_even_complex (x : ℂ) (hQ : 1-x^2 ∈ Complex.slitPlane) :
    let L := fun t : ℂ => Complex.log (1-t^2)
    let A := fun t => ComplexFunctions.arcsinh (ComplexFunctions.sqrt (-1)*t)
    let Z := fun t => -Complex.exp (-2*A t)
    HasDerivAt (fun t => (A t*(L t-2*Complex.log (1-Z t))-(A t)^2+
      Heads.complexPolyLog 2 (Z t))/ComplexFunctions.sqrt (-1))
      (L x/ComplexFunctions.sqrt (1-x^2)) x := by
  have hQ' : quadratic (1 : ℂ) (-1) x ∈ Complex.slitPlane := by
    simpa [quadratic, sub_eq_add_neg] using hQ
  have hD : PowerExtension.complex.powDefined (1*quadratic (1 : ℂ) (-1) x) 1 :=
    .inl (by simpa using hQ')
  have hW : logArgument PowerExtension.complex 1 1 1 (-1) 1 x ∈ Complex.slitPlane := by
    simpa [logArgument, PowerExtension.complex] using hQ'
  have h := rubi_extension_03_04_arcsinh_base_complex_quadratic_holds_complex 0 1 1 1 (-1) 1 x 1
    zero_lt_one (by norm_num) (by simpa using hQ') (by simpa using hD) (by simpa using hW)
  dsimp only at h ⊢
  simpa [complex_log_unit_power, quadratic, OSR.Toolkit.complex_sqrt_one, sub_eq_add_neg] using h

/-- Row 52482 is at the Q1 resonance: no log-weighted even base is
needed. The bare circular primitive is expressed via complex `ArcSinh`. -/
theorem worked52482_complex (x : ℂ) (hx : x ≠ 0) (hQ : quadratic 1 (-1) x ∈ Complex.slitPlane) :
    let S := fun t => ComplexFunctions.sqrt (quadratic 1 (-1) t)
    let L := fun t => Complex.log (quadratic 1 (-1) t)
    HasDerivAt (fun t => -(S t * L t)/t -
      2*(ComplexFunctions.arcsinh (ComplexFunctions.sqrt (-1)*t)/ComplexFunctions.sqrt (-1)))
      (x^(-2 : ℤ)*L x/S x) x := by
  dsimp only
  let L := fun t : ℂ => Complex.log (quadratic 1 (-1) t)
  have dq : HasDerivAt (quadratic (1 : ℂ) (-1)) (2*(-1)*x) x := by
    unfold quadratic
    exact ((((hasDerivAt_id' x).pow 2).const_mul (-1)).const_add 1).congr_deriv (by ring)
  have dL : HasDerivAt L (2*(1 : ℂ)*(-1)*x/quadratic 1 (-1) x) x :=
    ((Complex.hasDerivAt_log hQ).comp x dq).congr_deriv (by ring)
  have hd : PowerExtension.complex.powDefined (1*quadratic (1 : ℂ) (-1) x) 1 :=
    .inl (by simpa using hQ)
  have hw : logArgument PowerExtension.complex 1 1 1 (-1) 1 x ∈ Complex.slitPlane := by
    simpa [logArgument, PowerExtension.complex] using hQ
  have db := rubi_extension_03_04_arcsinh_base_complex_quadratic_holds_complex 1 0 1 1 (-1) 1 x 1
    zero_lt_one (by norm_num) hQ hd hw
  have dV : HasDerivAt (fun t => ComplexFunctions.arcsinh
      (ComplexFunctions.sqrt (-1)*t)/ComplexFunctions.sqrt (-1))
      (weight PowerExtension.complex 1 (-1) (-1/2) 0 x) x := by
    dsimp only at db
    simpa [logFactor, OSR.Toolkit.complex_sqrt_one, weight, PowerExtension.complex,
      ComplexFunctions.sqrt, show (-1/2 : ℂ) = -(2⁻¹) by ring, Complex.cpow_neg, one_div] using db
  have d := half_power_order_up_at_neg_two PowerDerivativeLaws.complex (.inl hQ) hx one_ne_zero dL dV
  convert d using 1
  · funext t
    simp only [weight, PowerExtension.complex, zpow_neg_one, L, ComplexFunctions.sqrt]
    rw [show ((-1/2)+1 : ℂ) = 2⁻¹ by ring]
    ring
  · simp only [weight, PowerExtension.complex, ComplexFunctions.sqrt, L]
    rw [show (-1/2 : ℂ) = -(2⁻¹) by ring, Complex.cpow_neg]
    ring

/-- Row 52504, also covering row 52517 by replacing `g` by `-g`. -/
theorem worked_reciprocal_four_real (a b c d g p x : ℝ) (hg : g ≠ 0) (hx : x ≠ 0)
    (hQ : 0 < 4+g*x^2) (hD : PowerExtension.real.powDefined (4*d+d*g*x^2) p)
    (hW : 0 < c*PowerExtension.real.pow (4*d+d*g*x^2) p) :
    let Y := fun t => Real.sqrt (4+g*t^2)/2
    let A := fun t => Real.artanh (if 0 < g then (Y t)⁻¹ else Y t)
    let L := fun t => a+b*Real.log (c*PowerExtension.real.pow (4*d+d*g*t^2) p)
    HasDerivAt (fun t => (-(L t-2*b*p*Real.log (Y t))*A t - b*p*(
      Heads.realPolyLog 2 (1-Y t) + Real.log (Y t)*Real.log (1+Y t) + Heads.realPolyLog 2 (-Y t)))/2)
      (L x/(x*Real.sqrt (4+g*x^2))) x := by
  have ea (t : ℝ) : d*quadratic 4 g t = 4*d+d*g*t^2 := by unfold quadratic; ring
  have h := rubi_extension_03_04_arctanh_base_holds_real a b c d 4 g p x (by norm_num) hg hx hQ
    (by rwa [ea]) (by simpa [logArgument, ea] using hW)
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp only at h ⊢
  have ea' (t : ℝ) : d*(4+g*t^2) = 4*d+d*g*t^2 := ea t
  simpa [logFactor, logArgument, ea', quadratic, hs] using h

end OSR.RubiExtension.Logarithms
