module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import OSR.SymbolicDerivative.Laws
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linter.Style
import OSR.ComplexArctan
import OSR.Core.Calculus
import OSR.SymbolicDerivative.ComplexInverseFunctions

@[expose] public section

/-! # The derivative laws for the complex functions. -/

namespace OSR.SymbolicDerivative
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable {I : FieldInterpretation 𝕜}

/-- The derivative facts of the complex interpretation (principal logarithm and principal
square root off the cut along the negative reals). -/
noncomputable def DerivativeLaws.complex : DerivativeLaws FieldInterpretation.complex where
  lnOk z := z ∈ Complex.slitPlane
  rootOk z := z ∈ Complex.slitPlane
  sin z := Complex.hasStrictDerivAt_sin z
  cos z := Complex.hasStrictDerivAt_cos z
  exp z := Complex.hasStrictDerivAt_exp z
  ln _ hz := Complex.hasStrictDerivAt_log hz
  root z _ hz _ := by
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
    have hs : ComplexFunctions.sqrt z ^ 2 = z := Complex.cpow_ofNat_inv_pow z 2
    have hs0 : ComplexFunctions.sqrt z ≠ 0 := by
      intro h0
      rw [h0] at hs
      exact hz0 (by simpa using hs.symm)
    have h := Complex.hasStrictDerivAt_cpow_const (c := (2⁻¹ : ℂ)) hz
    refine h.congr_deriv ?_
    rw [Complex.cpow_sub _ _ hz0, Complex.cpow_one]
    show 2⁻¹ * (ComplexFunctions.sqrt z / z) = 1 / (2 * ComplexFunctions.sqrt z)
    generalize ComplexFunctions.sqrt z = s at hs hs0 ⊢
    subst hs
    first | (field_simp; done) | (field_simp; ring)
  lnOpen z hz := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    exact Complex.slitPlane_ne_zero hw
  rootOpen z _ hz hn := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    exact ⟨hn, Or.inl hw⟩
  tanOk z := Complex.cos z ≠ 0
  arctanOk z := z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1)
  asinOk z := (1 - z ^ 2) ∈ Complex.slitPlane
  acosOk z := (1 - z ^ 2) ∈ Complex.slitPlane
  tan z hz := by simpa [FieldInterpretation.complex] using Complex.hasStrictDerivAt_tan hz
  tanOpen z hz := Complex.continuous_cos.continuousAt.eventually_ne hz
  arctan z hz := by
    simpa [FieldInterpretation.complex] using hasStrictDerivAt_complex_arctan hz
  arctanOpen z hz := by
    have hS : IsOpen ({w : ℂ | w.re ≠ 0} ∪ ({w : ℂ | -1 < w.im} ∩ {w : ℂ | w.im < 1})) :=
      (isOpen_ne_fun Complex.continuous_re continuous_const).union
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    have hz' : z ∈ {w : ℂ | w.re ≠ 0} ∪ ({w : ℂ | -1 < w.im} ∩ {w : ℂ | w.im < 1}) := by
      rcases hz with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2⟩
    filter_upwards [hS.mem_nhds hz'] with w hw
    have e1 : (1 + w ^ 2).re = 1 + w.re ^ 2 - w.im ^ 2 := by simp [sq]; ring
    have e2 : (1 + w ^ 2).im = 2 * w.re * w.im := by simp [sq]; ring
    change 1 + w ^ 2 ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff, e1, e2]
    replace hw : w.re ≠ 0 ∨ (-1 < w.im ∧ w.im < 1) := hw
    rcases hw with h | ⟨h1, h2⟩
    · by_cases h0 : w.im = 0
      · exact Or.inl (by rw [h0]; nlinarith [sq_nonneg w.re])
      · exact Or.inr (mul_ne_zero (mul_ne_zero two_ne_zero h) h0)
    · exact Or.inl (by nlinarith [sq_nonneg w.re])
  sinh z := Complex.hasStrictDerivAt_sinh z
  cosh z := Complex.hasStrictDerivAt_cosh z
  sinhDef _ := trivial
  coshDef _ := trivial
  asin z hz := by
    rw [zpow_ofNat]
    exact FnC.hasStrictDerivAt_arcsin hz
  asinOpen z hz :=
    (continuous_const.sub (continuous_pow 2)).continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds hz)
  acos z hz := by
    rw [zpow_ofNat]
    refine ((hasStrictDerivAt_const z ((Real.pi : ℂ) / 2)).sub
      (FnC.hasStrictDerivAt_arcsin hz)).congr_deriv ?_
    rw [zero_sub]
    rfl
  acosOpen z hz :=
    (continuous_const.sub (continuous_pow 2)).continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds hz)
  fnOk o z := match o with
    | .sec => Complex.cos z ≠ 0
    | .csc | .cot => Complex.sin z ≠ 0
    | .tanh | .sech => Complex.cosh z ≠ 0
    | .csch | .coth => Complex.sinh z ≠ 0
    | .arctanh => (1 + z) ∈ Complex.slitPlane ∧ (1 - z) ∈ Complex.slitPlane
    | .arcsinh => (z ^ 2 + 1) ∈ Complex.slitPlane
    | _ => False
  sec z hz := by
    have h := (hasStrictDerivAt_const z (1 : ℂ)).div (Complex.hasStrictDerivAt_cos z) hz
    convert h using 1
    · funext w; simp [FieldInterpretation.complex, ComplexFunctions.sec]
    · simp [FieldInterpretation.complex]
  csc z hz := by
    have h := (hasStrictDerivAt_const z (1 : ℂ)).div (Complex.hasStrictDerivAt_sin z) hz
    convert h using 1
    · funext w; simp [FieldInterpretation.complex, ComplexFunctions.csc]
    · simp [FieldInterpretation.complex]; ring
  cot z hz := by
    have h := (Complex.hasStrictDerivAt_cos z).div (Complex.hasStrictDerivAt_sin z) hz
    convert h using 1
    · funext w; simp [FieldInterpretation.complex, Complex.cot_eq_cos_div_sin]
    · have hs := Complex.sin_sq_add_cos_sq z
      simp [FieldInterpretation.complex]
      field_simp
      linear_combination hs
  tanh z hz := by
    have h := (Complex.hasStrictDerivAt_sinh z).div (Complex.hasStrictDerivAt_cosh z) hz
    convert h using 1
    · funext w; simp [FieldInterpretation.complex, Complex.tanh_eq_sinh_div_cosh]
    · have hs := Complex.cosh_sq_sub_sinh_sq z
      simp [FieldInterpretation.complex]
      field_simp
      linear_combination -hs
  sech z hz := by
    have h := (hasStrictDerivAt_const z (1 : ℂ)).div (Complex.hasStrictDerivAt_cosh z) hz
    convert h using 1
    · funext w; simp [FieldInterpretation.complex, ComplexFunctions.sech]
    · simp [FieldInterpretation.complex]; ring
  csch z hz := by
    have h := (hasStrictDerivAt_const z (1 : ℂ)).div (Complex.hasStrictDerivAt_sinh z) hz
    convert h using 1
    · funext w; simp [FieldInterpretation.complex, ComplexFunctions.csch]
    · simp [FieldInterpretation.complex]; ring
  coth z hz := by
    have h := (Complex.hasStrictDerivAt_cosh z).div (Complex.hasStrictDerivAt_sinh z) hz
    refine h.congr_deriv ?_
    have hc := Complex.cosh_sq_sub_sinh_sq z
    show (Complex.sinh z * Complex.sinh z - Complex.cosh z * Complex.cosh z) / Complex.sinh z ^ 2 =
      -(1 / Complex.sinh z ^ (2 : ℤ))
    rw [zpow_ofNat]
    field_simp
    linear_combination -hc
  arctanh z hz := by
    have hz1 : (1 + z) ≠ 0 := Complex.slitPlane_ne_zero hz.1
    have hz2 : (1 - z) ≠ 0 := Complex.slitPlane_ne_zero hz.2
    have h1 : HasStrictDerivAt (fun w : ℂ => 1 + w) 1 z := (hasStrictDerivAt_id z).const_add 1
    have h2 : HasStrictDerivAt (fun w : ℂ => 1 - w) (-1) z := (hasStrictDerivAt_id z).const_sub 1
    have hl := ((h1.clog hz.1).sub (h2.clog hz.2)).div_const 2
    refine hl.congr_deriv ?_
    have h3 : (1 : ℂ) - z ^ 2 ≠ 0 := by
      rw [show (1 : ℂ) - z ^ 2 = (1 + z) * (1 - z) by ring]
      exact mul_ne_zero hz1 hz2
    rw [zpow_ofNat]
    field_simp
    ring
  arcsinh z hz := by
    rw [zpow_ofNat]
    exact FnC.hasStrictDerivAt_arcsinh hz
  fnOpen o z hz := by
    cases o
    case sec => exact Complex.continuous_cos.continuousAt.eventually_ne hz
    case csc => exact Complex.continuous_sin.continuousAt.eventually_ne hz
    case cot => exact Complex.continuous_sin.continuousAt.eventually_ne hz
    case csch => exact Complex.continuous_sinh.continuousAt.eventually_ne hz
    case coth => exact Complex.continuous_sinh.continuousAt.eventually_ne hz
    case tanh => exact Complex.continuous_cosh.continuousAt.eventually_ne hz
    case sech => exact Complex.continuous_cosh.continuousAt.eventually_ne hz
    case arcsinh =>
      exact ((continuous_pow 2).add continuous_const).continuousAt.preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds hz)
    case arctanh =>
      have h1 : ∀ᶠ w in 𝓝 z, (1 + w) ∈ Complex.slitPlane :=
        (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          (Complex.isOpen_slitPlane.mem_nhds hz.1)
      have h2 : ∀ᶠ w in 𝓝 z, (1 - w) ∈ Complex.slitPlane :=
        (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
          (Complex.isOpen_slitPlane.mem_nhds hz.2)
      filter_upwards [h1, h2] with w a b
      exact ⟨a, b⟩
    all_goals exact hz.elim

end OSR.SymbolicDerivative
