module

public import OSR.SymbolicDerivative.Laws
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import OSR.Calculus -- shake: keep (Lean needs it here; no declaration says why)

@[expose] public section

/-! # The derivative laws for the real functions. -/

namespace OSR.SymbolicDerivative
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable {I : FieldInterpretation 𝕜}

/-- The derivative facts of the real interpretation. -/
noncomputable def DerivativeLaws.real : DerivativeLaws FieldInterpretation.real where
  lnOk z := 0 < z
  rootOk z := 0 < z
  sin z := Real.hasStrictDerivAt_sin z
  cos z := Real.hasStrictDerivAt_cos z
  exp z := Real.hasStrictDerivAt_exp z
  ln z hz := Real.hasStrictDerivAt_log hz.ne'
  root z n hz _ := by simpa [FieldInterpretation.real] using Real.hasStrictDerivAt_sqrt hz.ne'
  lnOpen z hz := by simpa [FieldInterpretation.real] using eventually_gt_nhds hz
  rootOpen z n hz hn := by
    filter_upwards [eventually_gt_nhds hz] with w hw
    exact ⟨hn, hw.le⟩
  tanOk z := Real.cos z ≠ 0
  arctanOk _ := True
  asinOk z := -1 < z ∧ z < 1
  acosOk z := -1 < z ∧ z < 1
  tan z hz := by simpa [FieldInterpretation.real] using Real.hasStrictDerivAt_tan hz
  tanOpen z hz := Real.continuous_cos.continuousAt.eventually_ne hz
  arctan z _ := by simpa [FieldInterpretation.real] using Real.hasStrictDerivAt_arctan z
  arctanOpen _ _ := Filter.Eventually.of_forall fun _ => trivial
  sinh z := Real.hasStrictDerivAt_sinh z
  cosh z := Real.hasStrictDerivAt_cosh z
  sinhDef _ := trivial
  coshDef _ := trivial
  asin z hz := by
    simpa [FieldInterpretation.real] using Real.hasStrictDerivAt_arcsin (by linarith [hz.1]) (by linarith [hz.2])
  asinOpen z hz := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
    exact ⟨hw.1.le, hw.2.le⟩
  acos z hz := by
    simpa [FieldInterpretation.real] using Real.hasStrictDerivAt_arccos (by linarith [hz.1]) (by linarith [hz.2])
  acosOpen z hz := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
    exact ⟨hw.1.le, hw.2.le⟩
  fnOk o z := match o with
    | .sec => Real.cos z ≠ 0
    | .csc | .cot => Real.sin z ≠ 0
    | .tanh | .sech => True
    | .csch => Real.sinh z ≠ 0
    | _ => False
  sec z hz := by
    have h := (hasStrictDerivAt_const z (1 : ℝ)).div (Real.hasStrictDerivAt_cos z) hz
    convert h using 1
    · funext w; simp [FieldInterpretation.real, RealFunctions.sec]
    · simp [FieldInterpretation.real]
  csc z hz := by
    have h := (hasStrictDerivAt_const z (1 : ℝ)).div (Real.hasStrictDerivAt_sin z) hz
    convert h using 1
    · funext w; simp [FieldInterpretation.real, RealFunctions.csc]
    · simp [FieldInterpretation.real]; ring
  cot z hz := by
    have h := (Real.hasStrictDerivAt_cos z).div (Real.hasStrictDerivAt_sin z) hz
    convert h using 1
    · funext w; simp [FieldInterpretation.real, Real.cot_eq_cos_div_sin]
    · have hs := Real.sin_sq_add_cos_sq z
      simp [FieldInterpretation.real]
      field_simp
      linear_combination hs
  tanh z _ := by
    have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    have h := (Real.hasStrictDerivAt_sinh z).div (Real.hasStrictDerivAt_cosh z) hc
    convert h using 1
    · funext w; simp [FieldInterpretation.real, Real.tanh_eq_sinh_div_cosh]
    · have hs := Real.cosh_sq_sub_sinh_sq z
      simp [FieldInterpretation.real]
      field_simp
      linear_combination -hs
  sech z _ := by
    have h := (hasStrictDerivAt_const z (1 : ℝ)).div (Real.hasStrictDerivAt_cosh z) (Real.cosh_pos z).ne'
    convert h using 1
    · funext w; simp [FieldInterpretation.real, RealFunctions.sech]
    · simp [FieldInterpretation.real]; ring
  csch z hz := by
    have h := (hasStrictDerivAt_const z (1 : ℝ)).div (Real.hasStrictDerivAt_sinh z) hz
    convert h using 1
    · funext w; simp [FieldInterpretation.real, RealFunctions.csch]
    · simp [FieldInterpretation.real]; ring
  coth _ hz := False.elim hz
  arctanh _ hz := False.elim hz
  arcsinh _ hz := False.elim hz
  fnOpen o z hz := by
    cases o
    case sec => exact Real.continuous_cos.continuousAt.eventually_ne hz
    case csc => exact Real.continuous_sin.continuousAt.eventually_ne hz
    case cot => exact Real.continuous_sin.continuousAt.eventually_ne hz
    case csch => exact Real.continuous_sinh.continuousAt.eventually_ne hz
    case tanh => exact Filter.Eventually.of_forall fun _ => trivial
    case sech => exact Filter.Eventually.of_forall fun _ => trivial
    all_goals exact hz.elim

end OSR.SymbolicDerivative
