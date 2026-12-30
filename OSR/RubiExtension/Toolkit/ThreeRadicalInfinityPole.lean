module

public import OSR.RubiExtension.Toolkit.ThreeRadicalDomains
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.FractionalPower.InverseFunctions
import OSR.Toolkit.EllipticPiComplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The third-kind pole above infinity for three quadratic radicals -/
namespace OSR.RubiExtension.Toolkit

open OSR OSR.Heads Filter Topology

private theorem infinity_pole_weight {K : Type} [Field K] {γ α x l y : K}
    (hL : γ-α ≠ 0) (hC : 1+γ*x^2 ≠ 0) (hl : l^2 = γ-α) (hy : y^2 = 1+γ*x^2) :
    1-(γ/(γ-α))*(l*x/y)^2 = (1+γ*x^2)⁻¹ := by
  rw [div_pow,mul_pow,hl,hy]
  field_simp [hL,hC]
  ring

theorem real_three_radical_infinity_domain {α β γ x : ℝ} (hαγ : α < γ)
    (hA : 0 < 1+α*x^2) (hB : 0 < 1+β*x^2) (hC : 0 < 1+γ*x^2) :
    let k := (γ-β)/(γ-α)
    let n := γ/(γ-α)
    let w := Real.sqrt (γ-α)*x/Real.sqrt (1+γ*x^2)
    RealEllipticPiDomain n (Real.arcsin w) k := by
  obtain ⟨hw₀, hw₁, hd⟩ := real_three_radical_domains hαγ hA hB hC
  have hL := sub_pos.mpr hαγ
  have hw := infinity_pole_weight hL.ne' hC.ne' (Real.sq_sqrt hL.le) (Real.sq_sqrt hC.le)
  refine ⟨hd, ?_, fun _ => abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arcsin.mpr hw₀,
    Real.arcsin_lt_pi_div_two.mpr hw₁⟩⟩
  rw [Real.sin_arcsin hw₀.le hw₁.le, hw]
  exact inv_ne_zero hC.ne'

theorem complex_three_radical_infinity_domain {α β γ : ℝ} {x : ℂ} (hαγ : α < γ)
    (hA : 1+(α : ℂ)*x^2 ∈ Complex.slitPlane) (hB : 1+(β : ℂ)*x^2 ∈ Complex.slitPlane)
    (hC : 1+(γ : ℂ)*x^2 ∈ Complex.slitPlane) :
    let L := (γ : ℂ)-(α : ℂ)
    let k := ((γ : ℂ)-(β : ℂ))/L
    let n := (γ : ℂ)/L
    let s := ComplexFunctions.sqrt
    let w := s L*x/s (1+(γ : ℂ)*x^2)
    ComplexEllipticPiDomain n (ComplexFunctions.arcsin w) k := by
  obtain ⟨hcut,hF⟩ := complex_three_radical_domains hαγ hA hB hC
  have hs : Complex.sin (ComplexFunctions.arcsin
      (ComplexFunctions.sqrt ((γ : ℂ)-(α : ℂ))*x/ComplexFunctions.sqrt (1+(γ : ℂ)*x^2))) = _ :=
    FractionalPower.InverseFunctionValueLaws.complex.sin_arcsin _ hcut
  have hL : ((γ : ℂ)-(α : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hαγ.ne')
  have hw := infinity_pole_weight hL (Complex.slitPlane_ne_zero hC)
    (SymbolicDerivative.FnC.sqrt_sq _) (SymbolicDerivative.FnC.sqrt_sq _)
  refine ⟨hF.1, ?_, fun _ => OSR.Toolkit.abs_arcsin_re_lt_pi_div_two hcut⟩
  rw [hs, hw]
  simpa [one_div] using (complex_affine_ratio_slit (a := 0) (by simp) hC)

/-- The two points over infinity of the quartic give the Pi contribution
of the `x²` weight. Its pole test on this chart is automatic. -/
theorem real_three_radical_infinity_pole {α β γ x : ℝ} (hαγ : α < γ) (hγ₀ : γ ≠ 0)
    (hA : 0 < 1+α*x^2) (hB : 0 < 1+β*x^2) (hC : 0 < 1+γ*x^2) :
    let L := γ-α
    let k := (γ-β)/L
    let n := γ/L
    let φ (t : ℝ) := Real.arcsin (Real.sqrt L*t/Real.sqrt (1+γ*t^2))
    HasDerivAt (fun t => (realEllipticPi n (φ t) k/Real.sqrt L - realEllipticF (φ t) k/Real.sqrt L)/γ)
      (x^2/(Real.sqrt (1+α*x^2)*Real.sqrt (1+β*x^2)*Real.sqrt (1+γ*x^2))) x := by
  have hL := sub_pos.mpr hαγ
  have hw := infinity_pole_weight hL.ne' hC.ne' (Real.sq_sqrt hL.le) (Real.sq_sqrt hC.le)
  have hπ := real_three_radical_third (n := γ/(γ-α)) hαγ hA hB hC (by rw [hw]; exact inv_ne_zero hC.ne')
  have hF := real_three_radical_first hαγ hA hB hC
  refine ((hπ.fun_sub hF).div_const γ).congr_deriv ?_
  dsimp only
  rw [hw, mul_inv, inv_inv]
  generalize Real.sqrt (1+α*x^2)*Real.sqrt (1+β*x^2)*Real.sqrt (1+γ*x^2) = Y
  field_simp [hγ₀]
  ring

/-- The reciprocal of the last normalized radicand stays on the complex
slit chart, so this third-kind pole needs no extra cut or re-centering. -/
theorem complex_three_radical_infinity_pole {α β γ : ℝ} {x : ℂ} (hαγ : α < γ) (hγ₀ : γ ≠ 0)
    (hA : 1+(α : ℂ)*x^2 ∈ Complex.slitPlane) (hB : 1+(β : ℂ)*x^2 ∈ Complex.slitPlane)
    (hC : 1+(γ : ℂ)*x^2 ∈ Complex.slitPlane) :
    let L := (γ : ℂ)-(α : ℂ)
    let k := ((γ : ℂ)-(β : ℂ))/L
    let n := (γ : ℂ)/L
    let s := ComplexFunctions.sqrt
    let φ (t : ℂ) := ComplexFunctions.arcsin (s L*t/s (1+(γ : ℂ)*t^2))
    HasDerivAt (fun t => (complexEllipticPi n (φ t) k/s L - complexEllipticF (φ t) k/s L)/(γ : ℂ))
      (x^2/(s (1+(α : ℂ)*x^2)*s (1+(β : ℂ)*x^2)*s (1+(γ : ℂ)*x^2))) x := by
  let L := (γ : ℂ)-(α : ℂ)
  have hL : L ∈ Complex.slitPlane := by
    dsimp [L]
    rw [← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]
    exact sub_pos.mpr hαγ
  have hw := infinity_pole_weight (Complex.slitPlane_ne_zero hL) (Complex.slitPlane_ne_zero hC)
    (SymbolicDerivative.FnC.sqrt_sq L) (SymbolicDerivative.FnC.sqrt_sq _)
  have hi : (1+(γ : ℂ)*x^2)⁻¹ ∈ Complex.slitPlane := by
    simpa [one_div] using (complex_affine_ratio_slit (a := 0) (by simp) hC)
  have hπ := complex_three_radical_third (n := (γ : ℂ)/L) hL hA hB hC
    (complex_affine_ratio_slit hA hC) (complex_affine_ratio_slit hB hC) (by rw [hw]; exact hi)
  have hπ' := hπ.congr_of_eventuallyEq (by
    filter_upwards [complex_three_radical_sheet_eq_one hA hB hC] with t ht
    rw [ht,one_mul])
  have hF := complex_three_radical_first_real_slopes hαγ hA hB hC
  push_cast at hF
  refine ((hπ'.fun_sub hF).div_const (γ : ℂ)).congr_deriv ?_
  dsimp only
  rw [hw, inv_inv]
  generalize ComplexFunctions.sqrt (1+(α : ℂ)*x^2)*ComplexFunctions.sqrt (1+(β : ℂ)*x^2)*
    ComplexFunctions.sqrt (1+(γ : ℂ)*x^2) = Y
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ₀
  field_simp [hγc]
  ring

/-- Restore the three original positive intercepts in the real formula. -/
theorem real_three_binomial_infinity_pole {a b c d e f x : ℝ}
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (horder : b/a < f/e) (hf : f ≠ 0)
    (hU : 0 < a+b*x^2) (hV : 0 < c+d*x^2) (hW : 0 < e+f*x^2) :
    let L := f/e-b/a
    let k := (f/e-d/c)/L
    let n := (f/e)/L
    let φ (t : ℝ) := Real.arcsin (Real.sqrt L*t/Real.sqrt (1+(f/e)*t^2))
    HasDerivAt (fun t => (realEllipticPi n (φ t) k - realEllipticF (φ t) k)/
        (Real.sqrt L*Real.sqrt a*Real.sqrt c*Real.sqrt e*(f/e)))
      (x^2/(Real.sqrt (a+b*x^2)*Real.sqrt (c+d*x^2)*Real.sqrt (e+f*x^2))) x := by
  have scaled {i j : ℝ} (hi : 0 < i) : i+j*x^2 = i*(1+(j/i)*x^2) := by field_simp [hi.ne']
  have positive {i j : ℝ} (hi : 0 < i) (h : 0 < i+j*x^2) : 0 < 1+(j/i)*x^2 := by
    rw [scaled hi] at h
    exact pos_of_mul_pos_right h hi.le
  have hd := (real_three_radical_infinity_pole horder (div_ne_zero hf he.ne')
    (positive ha hU) (positive hc hV) (positive he hW)).div_const (Real.sqrt a*Real.sqrt c*Real.sqrt e)
  convert hd using 1
  · funext t
    simp only [sub_div, div_div, mul_assoc, mul_right_comm]
    ac_rfl
  · rw [scaled ha,scaled hc,scaled he,Real.sqrt_mul ha.le,Real.sqrt_mul hc.le,Real.sqrt_mul he.le]
    simp only [div_div]
    ac_rfl

/-- Restore the three original positive intercepts on the complex chart
with real coefficients. The output is a primitive of the source sheet. -/
theorem complex_three_binomial_infinity_pole {a b c d e f : ℝ} {x : ℂ}
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (horder : b/a < f/e) (hf : f ≠ 0)
    (hU : (a : ℂ)+(b : ℂ)*x^2 ∈ Complex.slitPlane)
    (hV : (c : ℂ)+(d : ℂ)*x^2 ∈ Complex.slitPlane)
    (hW : (e : ℂ)+(f : ℂ)*x^2 ∈ Complex.slitPlane) :
    let L := (f : ℂ)/(e : ℂ)-(b : ℂ)/(a : ℂ)
    let k := ((f : ℂ)/(e : ℂ)-(d : ℂ)/(c : ℂ))/L
    let n := ((f : ℂ)/(e : ℂ))/L
    let s := ComplexFunctions.sqrt
    let φ (t : ℂ) := ComplexFunctions.arcsin (s L*t/s (1+((f : ℂ)/(e : ℂ))*t^2))
    HasDerivAt (fun t => (complexEllipticPi n (φ t) k - complexEllipticF (φ t) k)/
        (s L*s (a : ℂ)*s (c : ℂ)*s (e : ℂ)*((f : ℂ)/(e : ℂ))))
      (x^2/(s ((a : ℂ)+(b : ℂ)*x^2)*s ((c : ℂ)+(d : ℂ)*x^2)*s ((e : ℂ)+(f : ℂ)*x^2))) x := by
  have scaled {i j : ℝ} (hi : 0 < i) : (i : ℂ)+(j : ℂ)*x^2 = (i : ℂ)*(1+((j/i : ℝ) : ℂ)*x^2) := by
    push_cast
    field_simp [show (i : ℂ) ≠ 0 by exact_mod_cast hi.ne']
  have slit {i j : ℝ} (hi : 0 < i) (h : (i : ℂ)+(j : ℂ)*x^2 ∈ Complex.slitPlane) :
      1+((j/i : ℝ) : ℂ)*x^2 ∈ Complex.slitPlane := (slit_positive_scale hi).mp (scaled hi ▸ h)
  have hA := slit ha hU
  have hB := slit hc hV
  have hC := slit he hW
  have hd := (complex_three_radical_infinity_pole horder (div_ne_zero hf he.ne') hA hB hC).div_const
    (ComplexFunctions.sqrt (a : ℂ)*ComplexFunctions.sqrt (c : ℂ)*ComplexFunctions.sqrt (e : ℂ))
  push_cast at hd
  convert hd using 1
  · funext t
    simp only [sub_div, div_div, mul_assoc, mul_right_comm]
    ac_rfl
  · rw [scaled ha,scaled hc,scaled he,sqrt_positive_scale ha hA,sqrt_positive_scale hc hB,sqrt_positive_scale he hC]
    push_cast
    simp only [div_div]
    ac_rfl

end OSR.RubiExtension.Toolkit
