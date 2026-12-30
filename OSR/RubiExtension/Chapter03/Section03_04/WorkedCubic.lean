module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import OSR.Toolkit.ComplexSquareRoots
import OSR.FractionalPower.InverseFunctions
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

/-! # The cubic work rows after monomial-order reduction -/

namespace OSR.RubiExtension.Logarithms

open OSR.Calculus OSR.FractionalPower

private theorem cubic_closed_form {K : Type} [NontriviallyNormedField K] [CharZero K]
    {S L : K → K} {f g β x : K} (hg : g ≠ 0) (hs : S x ≠ 0)
    (eqS : (S x)^2 = quadratic f g x)
    (dS : HasDerivAt S (g*x/S x) x)
    (dL : HasDerivAt L (2*β*g*x/quadratic f g x) x) :
    HasDerivAt (fun t => ((S t)^3*(L t-2*β/3)/3-f*S t*(L t-2*β))/g^2)
      (x^3*L x/S x) x := by
  have h₃ := ((dS.pow 3).mul (dL.sub_const (2*β/3))).div_const 3
  have h₁ := (dS.const_mul f).mul (dL.sub_const (2*β))
  apply ((h₃.sub h₁).div_const (g^2)).congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  rw [← eqS]
  field_simp [hs, hg]
  have e : (S x)^2-f-g*x^2 = 0 := by rw [eqS, quadratic]; ring
  linear_combination (3*x*L x)*e

private theorem d_quadratic {K : Type} [NontriviallyNormedField K] (f g x : K) :
    HasDerivAt (quadratic f g) (2*g*x) x := by
  unfold quadratic
  convert (((hasDerivAt_id' x).pow 2).const_mul g).const_add f using 1
  ring

/-- Row 52528 and the sign specializations 52515, 52541 and 52475.
The bare residual from Q1 has been integrated, leaving no residual integrals. -/
theorem workedCubic_real (a b c d f g p x : ℝ) (hg : g ≠ 0)
    (hQ : 0 < quadratic f g x)
    (hD : PowerExtension.real.powDefined (d*quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x) :
    let S := fun t => Real.sqrt (quadratic f g t)
    let L := logFactor PowerExtension.real Real.log a b c d f g p
    HasDerivAt (fun t => ((S t)^3*(L t-2*b*p/3)/3-f*S t*(L t-2*b*p))/g^2)
      (x^3*L x/S x) x := by
  dsimp only
  have ds := (Real.hasDerivAt_sqrt hQ.ne').comp x (d_quadratic f g x)
  let S := fun t => Real.sqrt (quadratic f g t)
  have ds' : HasDerivAt S (g*x/S x) x := ds.congr_deriv (by unfold S; ring)
  have eqS : (S x)^2 = quadratic f g x := Real.sq_sqrt hQ.le
  have hS0 : S x ≠ 0 := Real.sqrt_ne_zero'.2 hQ
  have dl := hasDerivAt_logFactor_real (a := a) (b := b) hD hW
  have h := cubic_closed_form (β := b*p) hg hS0 eqS ds' (dl.congr_deriv (by ring))
  convert h using 1
  funext t; ring

/-- The corresponding cubic work rows on the complex source domain. -/
theorem workedCubic_complex (a b c d f g p x : ℂ) (hg : g ≠ 0)
    (hQ : quadratic f g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane) :
    let S := fun t => ComplexFunctions.sqrt (quadratic f g t)
    let L := logFactor PowerExtension.complex Complex.log a b c d f g p
    HasDerivAt (fun t => ((S t)^3*(L t-2*b*p/3)/3-f*S t*(L t-2*b*p))/g^2)
      (x^3*L x/S x) x := by
  dsimp only
  let S := fun t => ComplexFunctions.sqrt (quadratic f g t)
  have hdQ : FieldInterpretation.complex.rootDefined (quadratic f g x) 2 :=
    ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl hQ⟩
  have hQ0 := Complex.slitPlane_ne_zero hQ
  have hS0 : S x ≠ 0 := (OSR.Toolkit.complex_sqrt_eq_zero _).not.2 hQ0
  have eqS : (S x)^2 = quadratic f g x := InverseFunctionDerivativeLaws.complex.root_sq _ hdQ
  have ds := (InverseFunctionDerivativeLaws.complex.root _ hdQ hQ0).comp x (d_quadratic f g x)
  have ds' : HasDerivAt S (g*x/S x) x := ds.congr_deriv (by
    change (2⁻¹ * (S x)⁻¹) * (2*g*x) = _
    ring)
  have dl := hasDerivAt_logFactor_complex (a := a) (b := b) hD hW
  have h := cubic_closed_form (β := b*p) hg hS0 eqS ds' (dl.congr_deriv (by ring))
  convert h using 1
  funext t; ring

/-- Row 52475 with the written real logarithm. -/
theorem worked52475_real (x : ℝ) (hQ : 0 < 1-x^2) :
    let S := fun t : ℝ => Real.sqrt (1-t^2)
    let L := fun t : ℝ => Real.log (1-t^2)
    HasDerivAt (fun t => (S t)^3*(L t-2/3)/3-S t*(L t-2)) (x^3*L x/S x) x := by
  have hQ' : 0 < quadratic (1 : ℝ) (-1) x := by simpa [quadratic, sub_eq_add_neg] using hQ
  have hD : PowerExtension.real.powDefined (1*quadratic (1 : ℝ) (-1) x) 1 :=
    .inl (by simpa using hQ')
  have hW : 0 < logArgument PowerExtension.real 1 1 1 (-1) 1 x := by
    simpa [logArgument, PowerExtension.real] using hQ'
  have h := workedCubic_real 0 1 1 1 1 (-1) 1 x (by norm_num) hQ' hD hW
  dsimp only at h ⊢
  norm_num [logFactor, logArgument, PowerExtension.real, quadratic, sub_eq_add_neg] at h ⊢
  exact h

/-- Row 52475 on the complex domain of its written heads. -/
theorem worked52475_complex (x : ℂ) (hQ : 1-x^2 ∈ Complex.slitPlane) :
    let S := fun t : ℂ => ComplexFunctions.sqrt (1-t^2)
    let L := fun t : ℂ => Complex.log (1-t^2)
    HasDerivAt (fun t => (S t)^3*(L t-2/3)/3-S t*(L t-2)) (x^3*L x/S x) x := by
  have hQ' : quadratic (1 : ℂ) (-1) x ∈ Complex.slitPlane := by
    simpa [quadratic, sub_eq_add_neg] using hQ
  have hD : PowerExtension.complex.powDefined (1*quadratic (1 : ℂ) (-1) x) 1 :=
    .inl (by simpa using hQ')
  have hW : logArgument PowerExtension.complex 1 1 1 (-1) 1 x ∈ Complex.slitPlane := by
    simpa [logArgument, PowerExtension.complex] using hQ'
  have h := workedCubic_complex 0 1 1 1 1 (-1) 1 x (by norm_num) hQ' hD hW
  dsimp only at h ⊢
  norm_num [logFactor, logArgument, PowerExtension.complex, quadratic, sub_eq_add_neg] at h ⊢
  exact h

end OSR.RubiExtension.Logarithms
