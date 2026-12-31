module

public import OSR.RubiExtension.Toolkit.ThreeRadicalDomains
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.FractionalPower.InverseFunctions
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.ComplexSquareRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Third kind for a finite pole in the original quadratic variable -/
namespace OSR.RubiExtension.Toolkit

open OSR OSR.Heads OSR.Toolkit Filter Topology

/-- A pole at `1+δ*x²=0` has characteristic `(γ-δ)/(γ-α)` in the
signed amplitude, even when the pole lies inside the real source chart. -/
private theorem finite_characteristic {K : Type} [Field K] {α γ δ x l y : K}
    (hL : γ-α ≠ 0) (hC : 1+γ*x^2 ≠ 0) (hl : l^2 = γ-α) (hy : y^2 = 1+γ*x^2) :
    1-((γ-δ)/(γ-α))*(l*x/y)^2 = (1+δ*x^2)/(1+γ*x^2) := by
  rw [div_pow,mul_pow,hl,hy]
  field_simp [hL,hC]
  ring

private theorem finite_weight {K : Type} [Field K] {γ δ x Y : K}
    (hγδ : γ-δ ≠ 0) (hD : 1+δ*x^2 ≠ 0) :
    (γ*Y⁻¹-δ*((1+δ*x^2)/(1+γ*x^2)*Y)⁻¹)/(γ-δ) = ((1+δ*x^2)*Y)⁻¹ := by
  by_cases hy : Y = 0
  · simp [hy]
  · field_simp [hγδ,hD,hy]
    ring

/-- The signed real arcsine is strictly between the endpoints, even on
the component beyond a simple pole. -/
theorem real_three_radical_finite_domain {α β γ δ x : ℝ} (hαγ : α < γ)
    (hA : 0 < 1+α*x^2) (hB : 0 < 1+β*x^2) (hC : 0 < 1+γ*x^2) (hD : 1+δ*x^2 ≠ 0) :
    let L := γ-α
    let k := (γ-β)/L
    let n := (γ-δ)/L
    let w := Real.sqrt L*x/Real.sqrt (1+γ*x^2)
    RealEllipticPiDomain n (Real.arcsin w) k := by
  obtain ⟨hw₀, hw₁, hd⟩ := real_three_radical_domains hαγ hA hB hC
  have hL := sub_pos.mpr hαγ
  have hw := finite_characteristic (δ := δ) hL.ne' hC.ne' (Real.sq_sqrt hL.le) (Real.sq_sqrt hC.le)
  refine ⟨hd, ?_, fun _ => abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arcsin.mpr hw₀,
    Real.arcsin_lt_pi_div_two.mpr hw₁⟩⟩
  rw [Real.sin_arcsin hw₀.le hw₁.le, hw]
  exact div_ne_zero hD hC.ne'

/-- Finite-pole primitive in the real variable. No positive sign is required
of the pole binomial: the real third-kind head works on either side. -/
theorem real_three_radical_finite_pole {α β γ δ x : ℝ} (hαγ : α < γ) (hγδ : γ ≠ δ)
    (hA : 0 < 1+α*x^2) (hB : 0 < 1+β*x^2) (hC : 0 < 1+γ*x^2) (hD : 1+δ*x^2 ≠ 0) :
    let L := γ-α
    let k := (γ-β)/L
    let n := (γ-δ)/L
    let φ (t : ℝ) := Real.arcsin (Real.sqrt L*t/Real.sqrt (1+γ*t^2))
    HasDerivAt (fun t => (γ*(realEllipticF (φ t) k/Real.sqrt L) -
        δ*(realEllipticPi n (φ t) k/Real.sqrt L))/(γ-δ))
      (((1+δ*x^2)*(Real.sqrt (1+α*x^2)*Real.sqrt (1+β*x^2)*Real.sqrt (1+γ*x^2)))⁻¹) x := by
  have hL := sub_pos.mpr hαγ
  have hw := finite_characteristic (δ := δ) hL.ne' hC.ne' (Real.sq_sqrt hL.le) (Real.sq_sqrt hC.le)
  have hπ := real_three_radical_third (n := (γ-δ)/(γ-α)) hαγ hA hB hC (by rw [hw]; exact div_ne_zero hD hC.ne')
  have hF := real_three_radical_first hαγ hA hB hC
  refine (((hF.const_mul γ).fun_sub (hπ.const_mul δ)).div_const (γ-δ)).congr_deriv ?_
  dsimp only
  rw [hw]
  exact finite_weight (sub_ne_zero.mpr hγδ) hD

/-- Complex domain test for this formula on a fixed chart, not a chart
re-centering. The pole binomial must itself be off the principal cut. -/
theorem complex_three_radical_finite_domain {α β γ δ : ℝ} {x : ℂ} (hαγ : α < γ)
    (hA : 1+(α : ℂ)*x^2 ∈ Complex.slitPlane) (hB : 1+(β : ℂ)*x^2 ∈ Complex.slitPlane)
    (hC : 1+(γ : ℂ)*x^2 ∈ Complex.slitPlane) (hD : 1+(δ : ℂ)*x^2 ∈ Complex.slitPlane) :
    let L := (γ : ℂ)-(α : ℂ)
    let k := ((γ : ℂ)-(β : ℂ))/L
    let n := ((γ : ℂ)-(δ : ℂ))/L
    let s := ComplexFunctions.sqrt
    let w := s L*x/s (1+(γ : ℂ)*x^2)
    ComplexEllipticPiDomain n (ComplexFunctions.arcsin w) k := by
  obtain ⟨hcut,hF⟩ := complex_three_radical_domains hαγ hA hB hC
  have hs : Complex.sin (ComplexFunctions.arcsin
      (ComplexFunctions.sqrt ((γ : ℂ)-(α : ℂ))*x/ComplexFunctions.sqrt (1+(γ : ℂ)*x^2))) = _ :=
    FractionalPower.InverseFunctionValueLaws.complex.sin_arcsin _ hcut
  have hL : ((γ : ℂ)-(α : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hαγ.ne')
  have hw := finite_characteristic (δ := (δ : ℂ)) hL (Complex.slitPlane_ne_zero hC)
    (SymbolicDerivative.FnC.sqrt_sq _) (SymbolicDerivative.FnC.sqrt_sq _)
  refine ⟨hF.1, ?_, fun _ => OSR.Toolkit.abs_arcsin_re_lt_pi_div_two hcut⟩
  rw [hs, hw]
  exact complex_affine_ratio_slit hD hC

/-- Complex finite-pole primitive with the source's principal sheet and
real normalized slopes. For a two-radical source set one slope to zero. -/
theorem complex_three_radical_finite_pole {α β γ δ : ℝ} {x : ℂ} (hαγ : α < γ) (hγδ : γ ≠ δ)
    (hA : 1+(α : ℂ)*x^2 ∈ Complex.slitPlane) (hB : 1+(β : ℂ)*x^2 ∈ Complex.slitPlane)
    (hC : 1+(γ : ℂ)*x^2 ∈ Complex.slitPlane) (hD : 1+(δ : ℂ)*x^2 ∈ Complex.slitPlane) :
    let L := (γ : ℂ)-(α : ℂ)
    let k := ((γ : ℂ)-(β : ℂ))/L
    let n := ((γ : ℂ)-(δ : ℂ))/L
    let s := ComplexFunctions.sqrt
    let φ (t : ℂ) := ComplexFunctions.arcsin (s L*t/s (1+(γ : ℂ)*t^2))
    HasDerivAt (fun t => ((γ : ℂ)*(complexEllipticF (φ t) k/s L) -
        (δ : ℂ)*(complexEllipticPi n (φ t) k/s L))/((γ : ℂ)-(δ : ℂ)))
      (((1+(δ : ℂ)*x^2)*(s (1+(α : ℂ)*x^2)*s (1+(β : ℂ)*x^2)*s (1+(γ : ℂ)*x^2)))⁻¹) x := by
  let L := (γ : ℂ)-(α : ℂ)
  have hL : L ∈ Complex.slitPlane := by
    dsimp [L]
    rw [← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]
    exact sub_pos.mpr hαγ
  have hC₀ := Complex.slitPlane_ne_zero hC
  have hw := finite_characteristic (δ := (δ : ℂ)) (Complex.slitPlane_ne_zero hL) hC₀
    (SymbolicDerivative.FnC.sqrt_sq L) (SymbolicDerivative.FnC.sqrt_sq _)
  have hπ := complex_three_radical_third (n := ((γ : ℂ)-(δ : ℂ))/L) hL hA hB hC
    (complex_affine_ratio_slit hA hC) (complex_affine_ratio_slit hB hC)
    (by rw [hw]; exact complex_affine_ratio_slit hD hC)
  have hπ' := hπ.congr_of_eventuallyEq (by
    filter_upwards [complex_three_radical_sheet_eq_one hA hB hC] with t ht
    rw [ht,one_mul])
  have hF := complex_three_radical_first_real_slopes hαγ hA hB hC
  push_cast at hF
  refine (((hF.const_mul (γ : ℂ)).fun_sub (hπ'.const_mul (δ : ℂ))).div_const ((γ : ℂ)-(δ : ℂ))).congr_deriv ?_
  dsimp only
  rw [hw]
  let s := ComplexFunctions.sqrt
  simpa only [mul_inv, div_eq_mul_inv] using
    (finite_weight (Y := s (1+(α : ℂ)*x^2)*s (1+(β : ℂ)*x^2)*s (1+(γ : ℂ)*x^2))
      (sub_ne_zero.mpr (by exact_mod_cast hγδ)) (Complex.slitPlane_ne_zero hD))

/-- Any normalized slope between two available radical slopes has an
admissible pole factor on the same fixed complex chart. -/
theorem complex_finite_pole_slit_of_between {α δ γ : ℝ} {z : ℂ} (hαδ : α ≤ δ) (hδγ : δ ≤ γ)
    (hA : 1+(α : ℂ)*z ∈ Complex.slitPlane) (hC : 1+(γ : ℂ)*z ∈ Complex.slitPlane) :
    1+(δ : ℂ)*z ∈ Complex.slitPlane := by
  by_cases h : z.im = 0
  · have ha : 0 < 1+α*z.re := by
      simpa [Complex.mem_slitPlane_iff,Complex.mul_re,Complex.mul_im,h] using hA
    have hc : 0 < 1+γ*z.re := by
      simpa [Complex.mem_slitPlane_iff,Complex.mul_re,Complex.mul_im,h] using hC
    apply Complex.mem_slitPlane_iff.mpr ∘ Or.inl
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rcases (le_total 0 z.re) with hz | hz
    · exact ha.trans_le (by gcongr)
    · exact hc.trans_le (add_le_add_right (mul_le_mul_of_nonpos_right hδγ hz) 1)
  · by_cases hd : δ = 0
    · simp [hd, Complex.one_mem_slitPlane]
    · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by
        simpa [Complex.mul_im] using mul_ne_zero hd h))

/-- Two radicals and an affine pole in the original coefficients. The pole
intercept can have either sign; it is not a square-root factor. -/
theorem real_two_binomial_finite_pole {a b c d e f x : ℝ}
    (ha : 0 < a) (hc : 0 < c) (he : e ≠ 0) (ho : b/a < d/c) (hne : d/c ≠ f/e)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : e+f*x^2 ≠ 0) :
    let γ := d/c
    let δ := f/e
    let L := γ-b/a
    let k := γ/L
    let n := (γ-δ)/L
    let φ (t : ℝ) := Real.arcsin (Real.sqrt L*t/Real.sqrt (1+γ*t^2))
    HasDerivAt (fun t => (γ*realEllipticF (φ t) k - δ*realEllipticPi n (φ t) k)/
        (Real.sqrt L*Real.sqrt a*Real.sqrt c*e*(γ-δ)))
      (((e+f*x^2)*(Real.sqrt (a+b*x^2)*Real.sqrt (c+d*x^2)))⁻¹) x := by
  have scale {i j : ℝ} (hi : i ≠ 0) : i+j*x^2 = i*(1+(j/i)*x^2) := by field_simp [hi]
  have pos {i j : ℝ} (hi : 0 < i) (h : 0 < i+j*x^2) : 0 < 1+(j/i)*x^2 := by
    rw [scale hi.ne'] at h
    exact pos_of_mul_pos_right h hi.le
  have hD : 1+(f/e)*x^2 ≠ 0 := right_ne_zero_of_mul (scale he ▸ hW)
  have hd := (real_three_radical_finite_pole (β := 0) ho hne (pos ha hU) (by norm_num)
    (pos hc hV) hD).div_const (Real.sqrt a*Real.sqrt c*e)
  convert hd using 1
  · funext t
    simp only [sub_zero, ← mul_div_assoc, ← sub_div, div_div]
    congr 1
    ring
  · rw [scale ha.ne', scale hc.ne', scale he, Real.sqrt_mul ha.le, Real.sqrt_mul hc.le]
    simp only [zero_mul,add_zero,Real.sqrt_one,mul_one,div_eq_mul_inv,mul_inv]
    ac_rfl

/-- Complex two-root finite-pole formula on the same ordered-slope chart.
The sign of the pole intercept does not affect the chart. -/
theorem complex_two_binomial_finite_pole {a b c d δ : ℝ} {e f x : ℂ}
    (ha : 0 < a) (hc : 0 < c) (he : e ≠ 0) (ho : b/a < d/c) (hne : d/c ≠ δ)
    (hδ : f/e = (δ : ℂ))
    (hU : (a : ℂ)+(b : ℂ)*x^2 ∈ Complex.slitPlane)
    (hV : (c : ℂ)+(d : ℂ)*x^2 ∈ Complex.slitPlane)
    (hD : 1+(δ : ℂ)*x^2 ∈ Complex.slitPlane) :
    let γ := (d : ℂ)/(c : ℂ)
    let δ := f/e
    let L := γ-(b : ℂ)/(a : ℂ)
    let k := γ/L
    let n := (γ-δ)/L
    let s := ComplexFunctions.sqrt
    let φ (t : ℂ) := ComplexFunctions.arcsin (s L*t/s (1+γ*t^2))
    HasDerivAt (fun t => (γ*complexEllipticF (φ t) k - δ*complexEllipticPi n (φ t) k)/
        (s L*s a*s c*e*(γ-δ)))
      ((((e : ℂ)+(f : ℂ)*x^2)*(s ((a : ℂ)+(b : ℂ)*x^2)*s ((c : ℂ)+(d : ℂ)*x^2)))⁻¹) x := by
  have scale {i j : ℝ} (hi : i ≠ 0) : (i : ℂ)+(j : ℂ)*x^2 = (i : ℂ)*(1+((j/i : ℝ) : ℂ)*x^2) := by
    push_cast
    field_simp [show (i : ℂ) ≠ 0 by exact_mod_cast hi]
  have slit {i j : ℝ} (hi : 0 < i) (h : (i : ℂ)+(j : ℂ)*x^2 ∈ Complex.slitPlane) :
      1+((j/i : ℝ) : ℂ)*x^2 ∈ Complex.slitPlane := (slit_positive_scale hi).mp (scale hi.ne' ▸ h)
  have hEsc : e+f*x^2 = e*(1+(δ : ℂ)*x^2) := by
    rw [← hδ]
    field_simp [he]
  have hd := (complex_three_radical_finite_pole (β := 0) ho hne (slit ha hU)
    (by simp [Complex.one_mem_slitPlane]) (slit hc hV) hD).div_const
      (ComplexFunctions.sqrt (a : ℂ)*ComplexFunctions.sqrt (c : ℂ)*(e : ℂ))
  push_cast at hd
  convert hd using 1
  · funext t
    simp only [hδ, sub_zero, ← mul_div_assoc, ← sub_div, div_div]
    congr 1
    ring
  · rw [scale ha.ne',scale hc.ne',hEsc,sqrt_positive_scale ha (slit ha hU),sqrt_positive_scale hc (slit hc hV)]
    push_cast
    simp only [zero_mul,add_zero,complex_sqrt_one,mul_one,div_eq_mul_inv,mul_inv]
    ac_rfl

end OSR.RubiExtension.Toolkit
