module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRule047
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.RealCosecantEllipticCharts

noncomputable section

/-! The real elliptic F primitive for cosecant divided by an affine cosecant radical.
The sign of sine selects the half-angle coordinate. The sign of the constant term of
its quartic selects a chart centered at zero or one starting at the outer root. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

@[expose] public section

def cosecantEllipticRealResult : Expr :=
  let a := Expr.var "a"
  let b := Expr.var "b"
  let f := Expr.var "f"
  let θ := Expr.app2 .add (.var "e") (.app2 .mul f (.var "x"))
  let s := Expr.app1 .sin θ
  let σ := Expr.app2 .div s (.app1 .abs s)
  let A := Expr.app2 .add a (.app2 .mul σ b)
  let B := Expr.app2 .sub (.app2 .mul σ b) a
  let y := Expr.app2 .div (.app1 .cos θ) (.app2 .add (.int 1) (.app2 .mul σ s))
  let P := Expr.app2 .div (.app2 .add (.int 1) (.app2 .div A (.app1 .abs A))) (.int 2)
  let N := Expr.app2 .sub (.int 1) P
  let r := Expr.app2 .add (.int 1) (.app2 .div A B)
  let z := Expr.app2 .div (.app2 .mul N (.app2 .sub (.int 1) (.pow y (.int 2)))) (.app2 .add P (.app2 .mul N r))
  let φ := Expr.app1 .arcsin (.app2 .add (.app2 .mul P y) (.app2 .root z (.int 2)))
  let m := Expr.app2 .add (.app2 .mul P (.app2 .div (.app1 .neg B) A)) (.app2 .mul N r)
  let k := Expr.app2 .div (.app2 .sub P (.app2 .div (.app2 .mul N y) (.app2 .add P (.app1 .abs y))))
    (.app2 .root (.app2 .add (.app2 .mul P A) (.app2 .mul N B)) (.int 2))
  let F := Expr.head ⟨"rubi1", "EllipticF"⟩ (.args [φ,m])
  .app2 .mul (.app2 .div (.int (-2)) f) (.app2 .mul k F)

/-- Both real elliptic charts, selected by absolute values, with the original conditions. -/
def rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormRealCharts : CalculusRule :=
  { rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedForm with
    id := "integration.rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormRealCharts"
    result := cosecantEllipticRealResult }

noncomputable def rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormRealCharts.heads : List HeadSemantics := [Heads.ellipticF]

theorem rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormRealCharts_holds_real : rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormRealCharts.HoldsForAllExponentsWithHeads
    rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormRealCharts.heads .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hhead : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = realEllipticF φ m := (EllipticFHeadHasItsMeaning.real hE).val
  have hdom : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ RealEllipticDomain φ m := (EllipticFHeadHasItsMeaning.real hE).dom
  simp [rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormRealCharts,rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedForm,cosecantEllipticRealResult,
    ConditionHoldsWithPowers,DefinedWithPowers,DefinedArgumentsWithPowers,evalWithPowers,evalArgumentsWithPowers,
    hhead,hdom,K.pow_two,K.pow_neg_one,FieldInterpretation.withHeadInterpretation,FieldInterpretation.real,
    intValue?_two_real,intValue?_neg_one_real] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨hab,hf,_,_⟩ := hcs
  have hab' : a^2-b^2 ≠ 0 := by simpa only [sub_eq_add_neg] using hab
  let s := fun v => Real.sin (e+f*v)
  have hs : ∀ᶠ v in 𝓝 t, s v ≠ 0 := hF.1
  simp only [RealFunctions.csc,one_div] at hF ⊢

  have hU : ∀ᶠ v in 𝓝 t, 0 < a+b*(s v)⁻¹ := hF.2.2.mono fun _ hv =>
    pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  obtain ⟨σ,hσ,hn⟩ := sine_sign_chart hs.self_of_nhds
  have hdata := (hn.and hU).mono fun v hv => (hasDerivAt_cosecant_chart hf hab' hσ hv.1.1 hv.2).1
  have d := (hasDerivAt_cosecant_chart hf hab' hσ hn.self_of_nhds.1 hU.self_of_nhds).2
  refine ⟨⟨hf,?_⟩,?_⟩
  · simp only [← eventually_and]
    filter_upwards [hs,hn,hdata] with v hsv hv hchart
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := hchart
    have hvσ : Real.sin (e+f*v) / |Real.sin (e+f*v)| = σ := hv.2
    have hr := (Real.sqrt_pos.2 h7).ne'
    have ha0 : |a+σ*b| ≠ 0 := abs_ne_zero.mpr h2
    rw [hvσ]
    dsimp only [ellipticChartPositive,ellipticChartArgument,ellipticChartAmplitude,ellipticChartParameter] at *
    simp only [neg_sub] at h10
    repeat' first | assumption | apply And.intro | exact h7.le
  · refine d.congr_of_eventuallyEq ?_
    filter_upwards [hn] with v hv
    have hvσ : Real.sin (e+f*v) / |Real.sin (e+f*v)| = σ := hv.2
    simp only [hvσ,ellipticChartAmplitude,ellipticChartArgument,ellipticChartFactor,ellipticChartParameter,ellipticChartPositive,neg_sub]

/-- The exterior chart occurs for `a = -3`, `b = 2`, `e = π/6`, `f = 1`, and `x = 0`. -/
theorem rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormRealCharts_instance :
    let R := rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormRealCharts
    let env : String → ℝ := fun s => if s = "e" then Real.pi/6 else if s = "a" then -3 else if s = "b" then 2 else 1
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) R.body := by
  dsimp only
  have K := PowerDerivativeLaws.real
  constructor
  · norm_num [rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormRealCharts,
      rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedForm,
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
    simp [rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedFormRealCharts,
      rubi04_05_01_02Rule047CscOverSqrtOfLinearInCscClosedForm, DefinedWithPowers,evalWithPowers,
      FieldInterpretation.real,intValue?_two_real,intValue?_neg_one_real,RealFunctions.csc,one_div,
      ← show s v = Real.sin (Real.pi/6+v) from rfl,hv.ne',hV.le,(Real.sqrt_pos.2 hV).ne']

end
end OSR.Rubi
