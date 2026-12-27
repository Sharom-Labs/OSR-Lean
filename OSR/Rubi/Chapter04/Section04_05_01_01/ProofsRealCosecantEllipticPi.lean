module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules015To019
public import OSR.Toolkit.RealCosecantEllipticCharts
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

/-- A real closed form for the inverse cosecant radical. -/
def rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormRealCharts : CalculusRule :=
  let R := rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm
  { R with
    id := "integration.rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormRealCharts"
    conditions := R.conditions.take 1 ++ (R.conditions.drop 3).take 1
    offCutComplex := []
    result := realCosecantEllipticPiResult (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.var "a") (.var "b") (.var "d") none }

noncomputable def rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormRealCharts.heads : List HeadSemantics := [Heads.ellipticF, Heads.ellipticPi]

theorem rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormRealCharts_holds_real : rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormRealCharts.HoldsForAllExponentsWithHeads
    rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormRealCharts.heads .real := by
  refine ⟨by simp [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormRealCharts.heads, AllHeadsHaveMeaning, Heads.ellipticF, Heads.ellipticPi], ?_⟩
  intro E hE env hcs t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have hFhead : E.Admits HeadSemantics.real [Heads.ellipticF] := by
    intro head hd; exact hE head (by simp at hd; simp [hd,rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormRealCharts.heads])
  have hPihead : E.Admits HeadSemantics.real [Heads.ellipticPi] := by
    intro head hd; exact hE head (by simp at hd; simp [hd,rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormRealCharts.heads])
  have hfval : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ,m] = realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hFhead).val
  have hfdom : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ,m] ↔ RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hFhead).dom
  have hpval : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n,φ,m] = realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hPihead n φ m).1
  have hpdom : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n,φ,m] ↔ RealEllipticPiDomain n φ m :=
    fun n φ m => (ReadsPi.real hPihead n φ m).2
  simp [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormRealCharts,rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm,realCosecantEllipticPiResult,
    ConditionHoldsWithPowers,DefinedWithPowers,DefinedArgumentsWithPowers,evalWithPowers,evalArgumentsWithPowers,
    hfval,hfdom,hpval,hpdom,K.pow_two,K.pow_neg_one,FieldInterpretation.withHeadInterpretation,FieldInterpretation.real,
    intValue?_two_real,intValue?_neg_one_real,RealFunctions.csc,one_div] at hcs hF ⊢
  generalize env "c" = e, env "d" = f, env "a" = a, env "b" = b at *
  obtain ⟨hab,hf⟩ := hcs
  have hab' : a^2-b^2 ≠ 0 := by simpa only [sub_eq_add_neg] using hab
  let s := fun v => Real.sin (e+f*v)
  have hs : ∀ᶠ v in 𝓝 t, s v ≠ 0 := hF.1.1
  have hU : ∀ᶠ v in 𝓝 t, 0 < a+b*(s v)⁻¹ := hF.2.mono fun _ hv =>
    pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  obtain ⟨σ,hσ,hn⟩ := sine_sign_chart hs.self_of_nhds
  have hσ2 : σ^2 = 1 := by rcases hσ with rfl|rfl <;> norm_num
  have hdata := (hn.and hU).mono fun v hv => (hasDerivAt_cosecant_chart hf hab' hσ hv.1.1 hv.2).1
  have hR (v : ℝ) (hv : 0 < σ*s v) (hu : 0 < a+b*(s v)⁻¹) :=
    hasDerivAt_cosecant_rational_chart hf hab' hσ hv hu (C := 1) (D := 1)
      one_ne_zero one_ne_zero (by norm_num) (by positivity)
  have hdom := (hn.and hU).mono fun v hv => (hR v hv.1.1 hv.2).1.2
  obtain ⟨⟨hvalue,_⟩,d⟩ := hR t hn.self_of_nhds.1 hU.self_of_nhds
  refine ⟨⟨⟨hf,hs⟩,?_⟩,?_⟩
  · simp only [← eventually_and]
    filter_upwards [hs,hn,hdata,hdom] with v hsv hv hchart hp
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := hchart
    have hvσ : Real.sin (e+f*v) / |Real.sin (e+f*v)| = σ := hv.2
    have hr := (Real.sqrt_pos.2 h7).ne'
    have ha0 : |a+σ*b| ≠ 0 := abs_ne_zero.mpr h2
    rw [hvσ]
    dsimp only [ellipticChartPositive,ellipticChartArgument,ellipticChartAmplitude,ellipticChartParameter,
      chartCharacteristic,chartPiCoefficient] at *
    simp only [one_mul,mul_one,div_one,neg_sub,mul_neg] at h10 hp
    repeat' first | assumption | apply And.intro | exact h7.le
  · refine ((d.const_mul σ).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hvalue]
      have hv : 2*(σ*s t)/((1+1)+(1-1)*(σ*s t)) = σ*s t := by ring
      change σ * ((s t)⁻¹ * (√(a+b*(s t)⁻¹))⁻¹ * _) = (√(a+b*(s t)⁻¹))⁻¹
      rw [hv]
      calc
        _ = σ^2 * ((s t)⁻¹ * s t) * (√(a+b*(s t)⁻¹))⁻¹ := by ring
        _ = _ := by rw [hσ2,inv_mul_cancel₀ hs.self_of_nhds,one_mul,one_mul]
    · filter_upwards [hn] with v hv
      have hvσ : Real.sin (e+f*v) / |Real.sin (e+f*v)| = σ := hv.2
      simp only [hvσ,ellipticChartAmplitude,ellipticChartArgument,ellipticChartFactor,ellipticChartParameter,
        ellipticChartPositive,chartCharacteristic,chartPiCoefficient,mul_one,div_one,one_mul,neg_sub]
      ring_nf

/-- The exterior chart occurs for `a = -3`, `b = 2`, `c = π/6`, `d = 1`, and `x = 0`. -/
theorem rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormRealCharts_instance :
    let R := rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormRealCharts
    let env : String → ℝ := fun s => if s = "c" then Real.pi/6 else if s = "a" then -3 else if s = "b" then 2 else 1
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) R.body := by
  dsimp only
  have K := PowerDerivativeLaws.real
  constructor
  · norm_num [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormRealCharts,
      rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm,
      ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,K.pow_two,intValue?_two_real,FieldInterpretation.real]
  · let s := fun v : ℝ => Real.sin (Real.pi/6+v)
    have h : ContinuousAt s 0 := Real.continuous_sin.continuousAt.comp (continuousAt_id.const_add _)
    have hs : s 0 = 1/2 := by simp [s,Real.sin_pi_div_six]
    have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < s v := h.eventually_const_lt (by rw [hs]; norm_num)
    have hu : ContinuousAt (fun v => -3+2*(s v)⁻¹) 0 := ((h.inv₀ (by rw [hs]; norm_num)).const_mul 2).const_add (-3)
    have hU : ∀ᶠ v : ℝ in 𝓝 0, 0 < -3+2*(s v)⁻¹ := hu.eventually_const_lt (by
      change 0 < -3+2*(s 0)⁻¹
      rw [hs]; norm_num)
    filter_upwards [hp,hU] with v hv hV
    simp [rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedFormRealCharts,
      rubi04_05_01_01Rule019OneOverSqrtOfLinearInCscClosedForm, DefinedWithPowers,evalWithPowers,
      FieldInterpretation.real,intValue?_two_real,intValue?_neg_one_real,RealFunctions.csc,one_div,
      ← show s v = Real.sin (Real.pi/6+v) from rfl,hv.ne',hV.le,(Real.sqrt_pos.2 hV).ne']

end OSR.Rubi
