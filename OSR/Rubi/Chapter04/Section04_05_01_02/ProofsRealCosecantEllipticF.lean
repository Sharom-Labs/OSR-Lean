module
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRule047
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticBoundedQuartic
import OSR.Toolkit.EllipticReal

noncomputable section

/-! The real elliptic F primitive for cosecant divided by an affine cosecant radical.
The sign of sine selects the half-angle coordinate. The sign of the constant term of
its quartic selects a chart centered at zero or one starting at the outer root. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

private theorem hasDerivAt_quartic_positive_constant {A B y : ℝ}
    (hA : 0 < A) (hy : y^2 < 1) (hQ : 0 < A+B*y^2) :
    let m := -B/A
    let Q := (1-y^2)*(A+B*y^2)
    RealEllipticDomain (Real.arcsin y) m ∧
    HasDerivAt (fun u => (√A)⁻¹ * realEllipticF (Real.arcsin u) m) (√Q)⁻¹ y := by
  dsimp only
  have hm : 1-(-B/A)*y^2 = (A+B*y^2)/A := by field_simp; ring
  have hm0 : 0 < 1-(-B/A)*y^2 := hm ▸ div_pos hQ hA
  have hb := neg_one_le_and_le_one_of_sq_eq (rfl : y^2 = y^2) (sub_nonneg.mpr hy.le)
  have hd := realEllipticDomain_arcsin hb.1 hb.2 hm0
  have hφ := hasDerivAt_arcsin_of_sq (hasDerivAt_id' y) (rfl : y^2 = y^2) (sub_pos.mpr hy)
  have hsin : 1-(-B/A)*Real.sin (Real.arcsin y)^2 = (A+B*y^2)/A := by
    rw [Real.sin_arcsin hb.1 hb.2,hm]
  refine ⟨hd, ((hasDerivAt_realEllipticF_comp hd hφ hsin).const_mul (√A)⁻¹).congr_deriv ?_⟩
  rw [mul_one,Real.sqrt_div hQ.le,Real.sqrt_mul (sub_nonneg.mpr hy.le)]
  field_simp [(Real.sqrt_pos.2 hA).ne']

private def ellipticChartPositive (A : ℝ) : ℝ := (1 + A/|A|)/2
private def ellipticChartArgument (A B y : ℝ) : ℝ :=
  let P := ellipticChartPositive A
  let N := 1-P
  P*y + √(N*(1-y^2)/(P+N*(1+A/B)))
private def ellipticChartAmplitude (A B y : ℝ) : ℝ := Real.arcsin (ellipticChartArgument A B y)
private def ellipticChartParameter (A B : ℝ) : ℝ :=
  let P := ellipticChartPositive A
  P*(-B/A)+(1-P)*(1+A/B)
private def ellipticChartFactor (A B y : ℝ) : ℝ :=
  let P := ellipticChartPositive A
  (P-(1-P)*y/(P+|y|))/√(P*A+(1-P)*B)

private theorem hasDerivAt_quartic_elliptic_chart {A B y : ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hy : y^2 < 1) (hQ : 0 < A+B*y^2) :
    let P := ellipticChartPositive A
    let N := 1-P
    P+N*(1+A/B) ≠ 0 ∧ P+|y| ≠ 0 ∧ 0 ≤ N*(1-y^2)/(P+N*(1+A/B)) ∧ 0 < P*A+N*B ∧
    -1 ≤ ellipticChartArgument A B y ∧ ellipticChartArgument A B y ≤ 1 ∧
    RealEllipticDomain (ellipticChartAmplitude A B y) (ellipticChartParameter A B) ∧
    HasDerivAt (fun u => ellipticChartFactor A B u * realEllipticF (ellipticChartAmplitude A B u) (ellipticChartParameter A B))
      (√((1-y^2)*(A+B*y^2)))⁻¹ y := by
  rcases lt_or_gt_of_ne hA with hneg|hpos
  · have hP : ellipticChartPositive A = 0 := by
      rw [ellipticChartPositive,abs_of_neg hneg,div_neg_eq_neg_div,div_self hA]; norm_num
    have hBp : 0 < B := by
      by_contra! hn
      linarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg y)]
    have hL : 0 < -A/B := div_pos (neg_pos.mpr hneg) hBp
    have hLy : -A/B < y^2 := (div_lt_iff₀ hBp).2 (by linarith)
    have hy0 : y ≠ 0 := by rintro rfl; norm_num at hQ; linarith
    have hl : 1+A/B = 1-(-A/B) := by ring
    have hD : 0 < 1+A/B := hl ▸ sub_pos.mpr (hLy.trans hy)
    obtain ⟨hd,hF,-⟩ := hasDerivAt_bounded_quartic_elliptic hBp hL hLy hy
    have hv : B*((y^2-(-A/B))*(1-y^2)) = (1-y^2)*(A+B*y^2) := by field_simp; ring
    dsimp only at hd hF

    rw [hv] at hF
    simp only [ellipticChartAmplitude, ellipticChartArgument, ellipticChartFactor, ellipticChartParameter, hP,zero_mul,sub_zero,one_mul,zero_add,mul_zero,zero_sub,ellipticChartAmplitude,
      ellipticChartFactor,ellipticChartParameter]
    have hr : 0 ≤ (1-y^2)/(1+A/B) := by positivity
    have hr' : (1-y^2)/(1+A/B) ≤ 1 := (div_le_one hD).2 (by linarith)
    refine ⟨hD.ne',abs_ne_zero.mpr hy0,hr,hBp,?_,?_,?_,?_⟩
    · linarith [Real.sqrt_nonneg ((1-y^2)/(1+A/B))]
    · exact (Real.sqrt_le_iff).2 ⟨zero_le_one, by simpa using hr'⟩
    · simpa only [hl,div_one] using hd
    · simpa only [hl,div_one,mul_one,neg_div,Real.mul_self_sqrt,div_div,neg_mul] using hF
  · have hP : ellipticChartPositive A = 1 := by
      rw [ellipticChartPositive,abs_of_pos hpos,div_self hA]; norm_num
    obtain ⟨hd,hF⟩ := hasDerivAt_quartic_positive_constant hpos hy hQ
    simp only [ellipticChartAmplitude,ellipticChartArgument,ellipticChartFactor,ellipticChartParameter,hP,sub_self,zero_mul,
      one_mul,add_zero,div_one,Real.sqrt_zero,zero_div,sub_zero,one_div]
    have hb := neg_one_le_and_le_one_of_sq_eq (rfl : y^2 = y^2) (sub_nonneg.mpr hy.le)
    exact ⟨one_ne_zero, (add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)).ne', le_rfl, hpos, hb.1,hb.2,hd,hF⟩

private theorem hasDerivAt_cosecant_half_angle {σ e f t : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : 0 < σ * Real.sin (e+f*t)) :
    let s := Real.sin (e+f*t)
    let y := fun v => Real.cos (e+f*v)/(1+σ*Real.sin (e+f*v))
    y t^2 = (1-σ*s)/(1+σ*s) ∧ HasDerivAt y (-(σ*f)/(1+σ*s)) t := by
  have h1 : 0 < 1+σ*Real.sin (e+f*t) := by linarith
  have hσ2 : σ^2=1 := by rcases hσ with rfl|rfl <;> norm_num
  have hu : HasDerivAt (fun v => e+f*v) f t := by
    simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  refine ⟨by simpa only [div_eq_mul_inv] using cos_div_one_add_sign_mul_sin_sq hσ h, ?_⟩
  refine (hu.cos.fun_div ((hu.sin.const_mul σ).const_add 1) h1.ne').congr_deriv ?_
  have htrig := Real.sin_sq_add_cos_sq (e+f*t)
  generalize Real.sin (e+f*t) = s at htrig h1 ⊢
  generalize Real.cos (e+f*t) = c at htrig ⊢
  generalize hd : 1+σ*s = D at h1 ⊢
  field_simp [h1.ne']
  rw [← hd]
  linear_combination -σ*f*htrig + f*s*hσ2

private theorem hasDerivAt_cosecant_chart {a b e f t σ : ℝ} (hf : f ≠ 0)
    (hab : a^2-b^2 ≠ 0) (hσ : σ = 1 ∨ σ = -1) (h : 0 < σ * Real.sin (e+f*t))
    (hU : 0 < a+b*(Real.sin (e+f*t))⁻¹) :
    let A := a+σ*b
    let B := σ*b-a
    let y := fun v => Real.cos (e+f*v)/(1+σ*Real.sin (e+f*v))
    let P := ellipticChartPositive A
    let N := 1-P
    let s := Real.sin (e+f*t)
    (1+σ*s ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧ P+N*(1+A/B) ≠ 0 ∧ P+|y t| ≠ 0 ∧
      0 ≤ N*(1-y t^2)/(P+N*(1+A/B)) ∧ 0 < P*A+N*B ∧
      -1 ≤ ellipticChartArgument A B (y t) ∧ ellipticChartArgument A B (y t) ≤ 1 ∧
      RealEllipticDomain (ellipticChartAmplitude A B (y t)) (ellipticChartParameter A B)) ∧
    HasDerivAt (fun v => (-2/f) * (ellipticChartFactor A B (y v) *
      realEllipticF (ellipticChartAmplitude A B (y v)) (ellipticChartParameter A B)))
      ((Real.sin (e+f*t))⁻¹ * (√(a+b*(Real.sin (e+f*t))⁻¹))⁻¹) t := by
  dsimp only
  let s := Real.sin (e+f*t)
  let A := a+σ*b
  let B := σ*b-a
  let D := 1+σ*s
  let U := a+b*s⁻¹
  let y := fun v => Real.cos (e+f*v)/(1+σ*Real.sin (e+f*v))
  have h0 : s ≠ 0 := right_ne_zero_of_mul h.ne'
  have hσ2 : σ^2=1 := by rcases hσ with rfl|rfl <;> norm_num
  have hD : 0 < D := by dsimp [D,s]; linarith
  have hA : A ≠ 0 := fun h0 => hab (by dsimp [A] at h0; linear_combination (a-σ*b)*h0 + b^2*hσ2)
  have hB : B ≠ 0 := fun h0 => hab (by dsimp [B] at h0; linear_combination -(a+σ*b)*h0 + b^2*hσ2)
  obtain ⟨hy,hd⟩ := hasDerivAt_cosecant_half_angle hσ h
  have h1 : 1-y t^2 = 2*(σ*s)/D := by
    change 1 - (Real.cos (e+f*t)/(1+σ*Real.sin (e+f*t)))^2 = _
    rw [hy]; change 1-(1-σ*s)/D = _
    field_simp [hD.ne']; dsimp [D]; ring
  have h2 : A+B*y t^2 = 2*(σ*s)*U/D := by
    change A+B*(Real.cos (e+f*t)/(1+σ*Real.sin (e+f*t)))^2 = _
    rw [hy]; change A+B*((1-σ*s)/D) = _
    dsimp only [D,A,B,U] at hD ⊢
    field_simp [hD.ne',h0]; ring
  obtain ⟨h3,h4,h5,h6,h7,h8,h9,hF⟩ := hasDerivAt_quartic_elliptic_chart hA hB
    (sub_pos.mp (h1 ▸ div_pos (mul_pos two_pos h) hD : 0 < 1-y t^2))
    (h2 ▸ div_pos (mul_pos (mul_pos two_pos h) hU) hD)
  refine ⟨⟨hD.ne',hA,hB,h3,h4,h5,h6,h7,h8,h9⟩, ((hF.comp t hd).const_mul (-2/f)).congr_deriv ?_⟩
  change (-2/f) * ((√((1-y t^2)*(A+B*y t^2)))⁻¹ * (-(σ*f)/D)) = s⁻¹*(√U)⁻¹
  have he : (1-y t^2)*(A+B*y t^2) = (2*(σ*s)/D)^2*U := by rw [h1,h2]; ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_pos (mul_pos two_pos h) hD).le]
  have hs0 : σ ≠ 0 := left_ne_zero_of_mul h.ne'
  field_simp [hf,hD.ne',h0,hs0,(Real.sqrt_pos.2 hU).ne']
  change s / (s * √U) = 1 / √U
  field_simp [h0,(Real.sqrt_pos.2 hU).ne']

private theorem sine_sign_chart {e f t : ℝ} (h : Real.sin (e+f*t) ≠ 0) :
    let s := fun v => Real.sin (e+f*v)
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ v in 𝓝 t, 0 < σ*s v ∧ s v / |s v| = σ := by
  let s := fun v => Real.sin (e+f*v)
  have hC : ContinuousAt s t := (Real.continuous_sin.continuousAt.comp
    ((continuousAt_id.const_mul f).const_add e))
  rcases lt_or_gt_of_ne h with h|h
  · refine ⟨-1, .inr rfl, (hC.eventually_lt_const h).mono fun v hv => ?_⟩
    exact ⟨by linarith, by rw [abs_of_neg hv,div_neg,div_self hv.ne]⟩
  · refine ⟨1, .inl rfl, (hC.eventually_const_lt h).mono fun v hv => ?_⟩
    exact ⟨by simpa using hv, by rw [abs_of_pos hv,div_self hv.ne']⟩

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
