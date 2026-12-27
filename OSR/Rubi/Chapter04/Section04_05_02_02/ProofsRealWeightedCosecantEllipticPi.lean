module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules024To033
public import OSR.Toolkit.RealCosecantEllipticCharts
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

/-- A real closed form for the inverse cosecant radical with an additional affine factor. -/
def rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedFormRealCharts : CalculusRule :=
  let R := rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedForm
  { R with
    id := "integration.rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedFormRealCharts"
    conditions := (R.conditions.drop 1).take 3 ++ R.conditions.drop 7
    offCutComplex := []
    result := realCosecantEllipticPiResult (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.var "a") (.var "b") (.var "f") (some (.var "c", .var "d")) }

noncomputable def rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedFormRealCharts.heads : List HeadSemantics := [Heads.ellipticF, Heads.ellipticPi]

theorem rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedFormRealCharts_holds_real : rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedFormRealCharts.HoldsForAllExponentsWithHeads
    rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedFormRealCharts.heads .real := by
  refine ⟨by simp [rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedFormRealCharts.heads, AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticPi], ?_⟩
  intro E hE env hcs t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have hFhead : E.Admits HeadSemantics.real [Heads.ellipticF] := by
    intro head hd; exact hE head (by simp at hd; simp [hd,rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedFormRealCharts.heads])
  have hPihead : E.Admits HeadSemantics.real [Heads.ellipticPi] := by
    intro head hd; exact hE head (by simp at hd; simp [hd,rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedFormRealCharts.heads])
  have hfval : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ,m] = realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hFhead).val
  have hfdom : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ,m] ↔ RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hFhead).dom
  have hpval : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n,φ,m] = realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hPihead n φ m).1
  have hpdom : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n,φ,m] ↔ RealEllipticPiDomain n φ m :=
    fun n φ m => (ReadsPi.real hPihead n φ m).2
  simp [rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedFormRealCharts,rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedForm,realCosecantEllipticPiResult,
    ConditionHoldsWithPowers,DefinedWithPowers,DefinedArgumentsWithPowers,evalWithPowers,evalArgumentsWithPowers,
    hfval,hfdom,hpval,hpdom,K.pow_two,K.pow_neg_one,FieldInterpretation.withHeadInterpretation,FieldInterpretation.real,
    intValue?_two_real,intValue?_neg_one_real,RealFunctions.csc,one_div] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hab,hcd,hf,hd⟩ := hcs
  have hab' : a^2-b^2 ≠ 0 := by simpa only [sub_eq_add_neg] using hab
  have hcd' : c^2-d^2 ≠ 0 := by simpa only [sub_eq_add_neg] using hcd
  let s := fun v => Real.sin (e+f*v)
  have hs : ∀ᶠ v in 𝓝 t, s v ≠ 0 := hF.1
  have hUV : ∀ᶠ v in 𝓝 t, 0 < a+b*(s v)⁻¹ ∧ c+d*(s v)⁻¹ ≠ 0 := hF.2.2.mono fun _ hv => by
    have h := ne_zero_of_or_pow_neg_one_defined_real hv fun w => mul_ne_zero w.1 w.2
    exact ⟨pos_of_sqrt_ne (left_ne_zero_of_mul h),right_ne_zero_of_mul h⟩
  obtain ⟨σ,hσ,hn⟩ := sine_sign_chart hs.self_of_nhds
  have hσ2 : σ^2 = 1 := by rcases hσ with rfl|rfl <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl|rfl <;> norm_num
  let C := c+σ*d
  let D := σ*d-c
  have hC : C ≠ 0 := fun h => hcd' (by dsimp [C] at h; linear_combination (c-σ*d)*h + d^2*hσ2)
  have hD : D ≠ 0 := fun h => hcd' (by dsimp [D] at h; linear_combination -(c+σ*d)*h + d^2*hσ2)
  have hCD : C+D ≠ 0 := by
    rw [show C+D = 2*σ*d by dsimp [C,D]; ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hσ0) hd
  let y := fun v => Real.cos (e+f*v)/(1+σ*s v)
  have hW (v : ℝ) (hv : 0 < σ*s v) (hw : c+d*(s v)⁻¹ ≠ 0) : C+D*(y v)^2 ≠ 0 := by
    have hs0 := right_ne_zero_of_mul hv.ne'
    have hden : 0 < 1+σ*s v := by linarith
    have hy := (hasDerivAt_cosecant_half_angle hσ hv).1
    change (y v)^2 = (1-σ*s v)/(1+σ*s v) at hy
    have eq : C+D*(y v)^2 = 2*(σ*s v)*(c+d*(s v)⁻¹)/(1+σ*s v) := by
      rw [hy]; dsimp only [C,D]
      field_simp [hs0,hden.ne']; ring
    rw [eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hv.ne') hw) hden.ne'
  have hdata := (hn.and hUV).mono fun _ hv => (hasDerivAt_cosecant_chart hf hab' hσ hv.1.1 hv.2.1).1
  have hR (v : ℝ) (hv : 0 < σ*s v) (hu : 0 < a+b*(s v)⁻¹ ∧ c+d*(s v)⁻¹ ≠ 0) :=
    hasDerivAt_cosecant_rational_chart hf hab' hσ hv hu.1 hC hD hCD (hW v hv hu.2)
  have hdom := (hn.and hUV).mono fun v hv => (hR v hv.1.1 hv.2).1.2
  obtain ⟨⟨hvalue,_⟩,der⟩ := hR t hn.self_of_nhds.1 hUV.self_of_nhds
  refine ⟨⟨hf,?_⟩,?_⟩
  · simp only [← eventually_and]
    filter_upwards [hs,hn,hdata,hdom] with v hsv hv hchart hp
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := hchart
    have hvσ : Real.sin (e+f*v) / |Real.sin (e+f*v)| = σ := hv.2
    have hr := (Real.sqrt_pos.2 h7).ne'
    have ha0 : |a+σ*b| ≠ 0 := abs_ne_zero.mpr h2
    rw [hvσ]
    dsimp only [ellipticChartPositive,ellipticChartArgument,ellipticChartAmplitude,ellipticChartParameter,
      chartCharacteristic,chartPiCoefficient,C,D] at *
    simp only [neg_sub] at h10 hp
    repeat' first | assumption | apply And.intro | exact h7.le
  · refine (der.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hvalue]
      have hs0 := hs.self_of_nhds
      have eq : (C+D)+(C-D)*(σ*s t) = 2*(σ*s t)*(c+d*(s t)⁻¹) := by
        dsimp only [C,D]
        field_simp [hs0]; ring
      change (s t)⁻¹ * (√(a+b*(s t)⁻¹))⁻¹ * (2*(σ*s t)/((C+D)+(C-D)*(σ*s t))) = _
      rw [eq]
      rw [div_mul_cancel_left₀ (mul_ne_zero two_ne_zero hn.self_of_nhds.1.ne') _]
      ring
    · filter_upwards [hn] with v hv
      have hvσ : Real.sin (e+f*v) / |Real.sin (e+f*v)| = σ := hv.2
      simp only [hvσ,ellipticChartAmplitude,ellipticChartArgument,ellipticChartFactor,ellipticChartParameter,
        ellipticChartPositive,chartCharacteristic,chartPiCoefficient,neg_sub,C,D]

/-- The exterior chart occurs for `a = -3`, `b = 2`, `e = π/6`, `f = 1`, `c = 1`, `d = 2`, and `x = 0`. -/
theorem rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedFormRealCharts_instance :
    let R := rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedFormRealCharts
    let env : String → ℝ := fun s => if s = "e" then Real.pi/6 else if s = "a" then -3 else if s = "b" ∨ s = "d" then 2 else 1
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) R.body := by
  dsimp only
  have K := PowerDerivativeLaws.real
  constructor
  · norm_num [rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedFormRealCharts,
      rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedForm,
      ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,K.pow_two,intValue?_two_real,FieldInterpretation.real]
  · let s := fun v : ℝ => Real.sin (Real.pi/6+v)
    have h : ContinuousAt s 0 := Real.continuous_sin.continuousAt.comp (continuousAt_id.const_add _)
    have hs : s 0 = 1/2 := by simp [s,Real.sin_pi_div_six]
    have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < s v := h.eventually_const_lt (by rw [hs]; norm_num)
    have hu : ContinuousAt (fun v => -3+2*(s v)⁻¹) 0 := ((h.inv₀ (by rw [hs]; norm_num)).const_mul 2).const_add (-3)
    have hU : ∀ᶠ v : ℝ in 𝓝 0, 0 < -3+2*(s v)⁻¹ := hu.eventually_const_lt (by
      change 0 < -3+2*(s 0)⁻¹
      rw [hs]; norm_num)
    have hW : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1+2*(s v)⁻¹ := hp.mono fun v hv => by positivity
    filter_upwards [hp,hU,hW] with v hv hV hw
    simp [rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedFormRealCharts,
      rubi04_05_02_02Rule024CscOverProductOfSqrtOfLinearInCscAndLinearInCscClosedForm, DefinedWithPowers,evalWithPowers,
      FieldInterpretation.real,intValue?_two_real,intValue?_neg_one_real,RealFunctions.csc,one_div,
      ← show s v = Real.sin (Real.pi/6+v) from rfl,hv.ne',hV.le,(Real.sqrt_pos.2 hV).ne',hw.ne']

end OSR.Rubi
