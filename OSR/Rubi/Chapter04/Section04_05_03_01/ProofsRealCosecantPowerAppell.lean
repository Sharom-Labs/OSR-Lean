module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRule011
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AppellF1Calc
import OSR.Toolkit.CosecantAppellReal
import OSR.Toolkit.RealRule
import OSR.Toolkit.WeightedCosecantAppell

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

/-- Real Appell expression using a signed cosecant coordinate and an anchor at the centre or
at the first zero of the affine base. -/
def cosecantPowerAppellRealResult : Expr :=
  let a := Expr.var "a"
  let b := Expr.var "b"
  let m := Expr.var "m"
  let f := Expr.var "f"
  let θ := Expr.app2 .add (.var "e") (.app2 .mul f (.var "x"))
  let sin := Expr.app1 .sin θ
  let σ := Expr.app2 .div sin (.app1 .abs sin)
  let q := Expr.app2 .mul σ (.app1 .csc θ)
  let u := Expr.app2 .div (.app1 .cot θ) (.app2 .root (.app2 .add (.int 1) q) (.int 2))
  let u2 := Expr.pow u (.int 2)
  let B := Expr.app2 .mul σ b
  let A := Expr.app2 .add a B
  let C := Expr.app2 .add (.var "A") (.app2 .mul σ (.var "B"))
  let D := Expr.app2 .mul σ (.var "B")
  let P := Expr.app2 .div (.app2 .add (.int 1) (.app2 .div A (.app1 .abs A))) (.int 2)
  let N := Expr.app2 .sub (.int 1) P
  let L := Expr.app2 .div (.app1 .neg A) B
  let NL := Expr.app2 .mul N L
  let z := Expr.app2 .add (.app2 .mul P u2) (.app2 .mul N (.app2 .sub u2 L))
  let r := Expr.app2 .add (.app2 .mul P (.app2 .div (.app1 .neg B) A))
    (.app2 .mul N (.app2 .div (.int (-1)) L))
  let s := Expr.app2 .div (.int (-1)) (.app2 .add (.int 2) NL)
  let g := Expr.app2 .add (.app2 .div P (.int 2)) (.app2 .mul N (.app2 .add m (.int 1)))
  let j := Expr.app2 .add (.app1 .neg (.app2 .mul P m)) (.app2 .div N (.int 2))
  let F := fun i => Expr.head ⟨"rubi1", "AppellF1"⟩ (.args
    [i, j, .app2 .div (.int 1) (.int 2), .app2 .add i (.int 1), .app2 .mul r z, .app2 .mul s z])
  let g2 := Expr.app2 .add g (.int 1)
  let sum := Expr.app2 .add (.app2 .mul (.app2 .div (.app2 .add C (.app2 .mul (.app2 .mul D N) L)) g) (F g))
    (.app2 .mul (.app2 .div (.app2 .mul D z) g2) (F g2))
  let Y := Expr.app2 .add (.app2 .mul P u) (.app2 .div (.app2 .mul N u) (.app2 .add P (.app1 .abs u)))
  let mass := Expr.pow (.app2 .add (.app2 .mul P A) (.app2 .mul N B)) m
  let rts := Expr.app2 .mul (.app2 .root (.app2 .add P NL) (.int 2))
    (.app2 .root (.app2 .add (.int 2) NL) (.int 2))
  let W := Expr.pow (.app2 .add P (.app2 .mul N z)) (.app2 .mul N (.app2 .add m (.int 1)))
  .app2 .mul (.app2 .div (.app1 .neg σ) f)
    (.app2 .mul (.app2 .div mass rts) (.app2 .mul (.app2 .mul Y W) sum))

/-- Real Appell F₁ closed form with both sine signs and both affine-base charts. -/
def rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormRealCharts : CalculusRule :=
  let R := rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm
  { R with
    id := "integration.rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormRealCharts"
    conditions := (R.conditions.drop 1).take 1 ++ (R.conditions.drop 4).take 1 ++
      [Condition.ne (.var "b") (.int 0), Condition.nint (.var "m")]
    result := cosecantPowerAppellRealResult }

noncomputable def rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormRealCharts.heads : List HeadSemantics := [appellF1]

set_option maxHeartbeats 400000 in
theorem rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormRealCharts_holds_real : rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormRealCharts.HoldsForAllExponentsWithHeads
    rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormRealCharts.heads .real := by
  refine ⟨appellF1_allHeadsHaveMeaning_real, ?_⟩
  intro E hE env hcs t hF
  have H := AppellF1DerivativeLaws.real (by simp [rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormRealCharts.heads]) hE
  have hvF : ∀ a b c d x y, E.head ⟨"rubi1","AppellF1"⟩ [a,b,c,d,x,y] = realAppellF1 a b c x y := H.head
  have hdF : ∀ a b c d x y, E.headDefined ⟨"rubi1","AppellF1"⟩ [a,b,c,d,x,y] ↔
      AppellF1Domain (· < 1) a b c d x y := H.dom
  have K := PowerDerivativeLaws.realWithHeads E
  have ht2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  simp [rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormRealCharts,
    rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm,cosecantPowerAppellRealResult,
    ConditionHoldsWithPowers,DefinedWithPowers,DefinedArgumentsWithPowers,evalWithPowers,evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation,FieldInterpretation.real,hvF,hdF,
    K.pow_two,ht2,RealFunctions.csc,one_div] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "A" = c, env "B" = d, env "m" = m at *
  obtain ⟨hab,hf,hb,hm⟩ := hcs
  have hab' : a^2-b^2 ≠ 0 := by simpa only [sub_eq_add_neg] using hab
  have hm' (k : ℤ) : m ≠ k := fun h => hm k ((intValue?_eq_some_iff _ _).2 h)
  let S := fun v => Real.sin (e+f*v)
  let Z := fun v => (S v)⁻¹
  have hs : ∀ᶠ v in 𝓝 t, S v ≠ 0 := hF.1.1
  have hU : ∀ᶠ v in 𝓝 t, 0 < a+b*Z v := hF.1.2.mono fun v hv =>
    RealRule.pos_of_not_int (fun ⟨k,h⟩ => hm' k h) hv
  obtain ⟨σ,hσ,hn⟩ := sine_sign_chart hs.self_of_nhds
  have hσ2 : σ^2 = 1 := by rcases hσ with rfl|rfl <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl|rfl <;> norm_num
  let B := σ*b
  let A := a+B
  let C := c+σ*d
  let D := σ*d
  let u := fun v => Real.cot (e+f*v)/√(1+σ*Z v)
  have hB : B ≠ 0 := mul_ne_zero hσ0 hb
  have hA : A ≠ 0 := fun h => hab' (by dsimp [A,B] at h; linear_combination (a-σ*b)*h + b^2*hσ2)
  have hL : -A/B ≠ 0 := div_ne_zero (neg_ne_zero.mpr hA) hB
  have hcoord (v : ℝ) (hv : 0 < σ*S v) := hasDerivAt_signed_cosecant_root hσ2 hv
  have hVz (v : ℝ) (hv : 0 < σ*S v) : A+B*(u v)^2 = a+b*Z v := by
    change A+B*(Real.cot (e+f*v)/√(1+σ*Z v))^2 = _
    rw [(hcoord v hv).1]
    dsimp only [A,B]
    linear_combination b*Z v*hσ2
  have hw (v : ℝ) (hv : 0 < σ*S v) : C+D*(u v)^2 = c+d*Z v := by
    change C+D*(Real.cot (e+f*v)/√(1+σ*Z v))^2 = _
    rw [(hcoord v hv).1]
    dsimp only [C,D]
    linear_combination d*Z v*hσ2
  have hcharts (v : ℝ) (hv : 0 < σ*S v) (hu : 0 < a+b*Z v) :=
    hasDerivAt_cosecant_appell_dual (C := C) (D := D) hA hB (show 0 < A+B*(u v)^2 from hVz v hv ▸ hu) hm'
  have hdata := (hn.and hU).mono fun v hv => (hcharts v hv.1.1 hv.2).1
  have hv := hn.self_of_nhds.1
  have der := ((hcharts t hv hU.self_of_nhds).2.comp t (hcoord t hv).2).const_mul (-σ/f)
  refine ⟨⟨⟨hs,hf⟩,?_⟩,?_⟩
  · simp only [hb,not_false_eq_true,and_true,true_and,← eventually_and]
    filter_upwards [hs,hn,hdata] with v hsv hv hchart
    obtain ⟨ha1,ha2,ha3,ha4,ha5,hg,hg2,hr,hs'⟩ := hchart
    have hvσ : Real.sin (e+f*v) / |Real.sin (e+f*v)| = σ := hv.2
    have hq0 : 0 < 1+σ*Z v := by
      have eq : (u v)^2 = σ*Z v-1 := (hcoord v hv.1).1
      linarith [sq_nonneg (u v)]
    have hg0 := fun h => hg ⟨0,by simpa using h⟩
    have hg20 := fun h => hg2 ⟨0,by simpa using h⟩
    have hA0 := abs_ne_zero.mpr hA
    have hAn := neg_ne_zero.mpr hA
    rw [hvσ]
    dsimp only [A,B,u,Z,S,ellipticChartPositive] at *
    simp only [← neg_div, neg_add_rev] at *
    simp only [AppellF1Domain]
    repeat' first | assumption | apply And.intro | apply Or.inl | exact hq0.le | exact (Real.sqrt_pos.2 hq0).ne' |
      exact ha1.le | exact ha2.le | exact ha3.ne' | exact ha2.ne' | exact True.intro |
      exact (Real.sqrt_pos.2 ha1).ne' | exact (Real.sqrt_pos.2 ha2).ne'
  · refine (der.congr_deriv ?_).congr_of_eventuallyEq ?_
    · change (-σ/f)*(2*((C+D*(u t)^2)*(A+B*(u t)^2)^m/√(2+(u t)^2)) *
        (-f/2*(1+(u t)^2)*√(2+(u t)^2))) = Z t*(a+b*Z t)^m*(c+d*Z t)
      rw [hw t hv,hVz t hv]
      have eU : 1+(u t)^2 = σ*Z t := by
        have eq : (u t)^2 = σ*Z t-1 := (hcoord t hv).1
        linarith
      rw [eU]
      field_simp [hf,(Real.sqrt_pos.2 (by positivity : 0 < 2+(u t)^2)).ne']
      rw [hσ2]
      simp only [one_mul,mul_comm b (Z t)]
    · filter_upwards [hn] with v hv
      have hvσ : Real.sin (e+f*v)/|Real.sin (e+f*v)| = σ := hv.2
      simp only [hvσ,A,B,C,D,u,Z,S,ellipticChartPositive,← neg_div,neg_add_rev,
        one_mul,mul_one,mul_assoc, Function.comp_apply]
      simp only [PowerExtension.realWithHeads, neg_div, neg_mul]


/-- The outer chart is used at `a = -3`, `b = 2`, `m = 1/3`, `e = π/6`, `f = 1`, and `x = 0`. -/
theorem rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormRealCharts_instance :
    let R := rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormRealCharts
    let env : String → ℝ := fun s => if s = "e" then Real.pi/6 else if s = "a" then -3 else if s = "b" then 2
      else if s = "m" then 1/3 else 1
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) R.body := by
  dsimp only
  have ht2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have K := PowerDerivativeLaws.real
  constructor
  · norm_num [rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormRealCharts,rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm,
      ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,K.pow_two,ht2,FieldInterpretation.real]
    intro k h
    have e := (intValue?_eq_some_iff _ _).1 h
    have e' : (1:ℝ) = 3*(k:ℝ) := by linarith
    have e'' : (1:ℤ) = 3*k := by exact_mod_cast e'
    omega
  · let s := fun v : ℝ => Real.sin (Real.pi/6+v)
    have h : ContinuousAt s 0 := Real.continuous_sin.continuousAt.comp (continuousAt_id.const_add _)
    have hs : s 0 = 1/2 := by simp [s,Real.sin_pi_div_six]
    have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < s v := h.eventually_const_lt (by rw [hs]; norm_num)
    have hu : ContinuousAt (fun v => -3+2*(s v)⁻¹) 0 := ((h.inv₀ (by rw [hs]; norm_num)).const_mul 2).const_add (-3)
    have hU : ∀ᶠ v : ℝ in 𝓝 0, 0 < -3+2*(s v)⁻¹ := hu.eventually_const_lt (by
      change 0 < -3+2*(s 0)⁻¹
      rw [hs]; norm_num)
    filter_upwards [hp,hU] with v hv hV
    simp [rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedFormRealCharts,rubi04_05_03_01Rule011CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm,DefinedWithPowers,evalWithPowers,FieldInterpretation.real,
      RealFunctions.csc,one_div,← show s v = Real.sin (Real.pi/6+v) from rfl,hv.ne']
    exact .inl hV

end OSR.Rubi
