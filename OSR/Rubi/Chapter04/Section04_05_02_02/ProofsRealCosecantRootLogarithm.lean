module
public import OSR.Heads.Hypergeometric2F1
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Secant

noncomputable section

/-! Real alternatives to the cosecant logarithm: the hypergeometric form removes the
quotient by the numerator radical at its zeros. The logarithm needs only an absolute
value in the parameter range where that radical never vanishes. -/

namespace OSR.Rubi

open OSR OSR.Toolkit Filter Topology

private theorem hasDerivAt_mul_continuous_of_eq_zero {C B : ℝ → ℝ} {t C' : ℝ}
    (hC : HasDerivAt C C' t) (hB : ContinuousAt B t) (hC0 : C t = 0) (hB0 : B t = 0) :
    HasDerivAt (fun v => C v * B v) 0 t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h := hC.tendsto_slope.mul (hB.mono_left nhdsWithin_le_nhds)
  rw [hB0, mul_zero] at h
  apply h.congr
  intro v
  simp only [slope, hC0, zero_mul, sub_zero, vsub_eq_sub, smul_eq_mul]
  ring

private theorem constant_cosecant_log_factor {S C : ℝ → ℝ} {a b c d f t C' : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0)
    (hs : HasDerivAt S (-(S t*C t*f)) t) (hC : HasDerivAt C C' t)
    (hUV : ∀ᶠ v in 𝓝 t, 0 < a+b*S v ∧ 0 ≤ c+d*S v ∧
      (a+b*S v)*(c+d*S v) = -(a*c)*C v^2) (hVp : 0 < c+d*S t) :
    HasDerivAt (fun v => a*c*C v/(b*f*Real.sqrt (a+b*S v)*Real.sqrt (c+d*S v))) 0 t := by
  let U := fun v => a+b*S v
  let V := fun v => c+d*S v
  let A := fun v => Real.sqrt (U v)
  let B := fun v => Real.sqrt (V v)
  let K := fun v => a*c*C v/(b*f*A v*B v)
  obtain ⟨hU, _, hUVt⟩ := hUV.self_of_nhds
  have hu := (hs.const_mul b).const_add a
  have hv := (hs.const_mul d).const_add c
  have hA : DifferentiableAt ℝ A t := hu.differentiableAt.sqrt hU.ne'
  have hB : DifferentiableAt ℝ B t := hv.differentiableAt.sqrt hVp.ne'
  have ha0 : A t ≠ 0 := (Real.sqrt_pos_of_pos hU).ne'
  have hb0 : B t ≠ 0 := (Real.sqrt_pos_of_pos hVp).ne'
  have cot0 : C t ≠ 0 := fun h => (mul_ne_zero hU.ne' hVp.ne') (by simpa [h] using hUVt)
  have den0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hf) ha0) hb0
  have hk0 : K t ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero ha hc) cot0) den0
  have hk : DifferentiableAt ℝ K t := (hC.differentiableAt.const_mul (a*c)).fun_div
    ((hA.const_mul (b*f)).fun_mul hB) den0
  have hnear : ∀ᶠ v in 𝓝 t, 0 < V v := hv.continuousAt.eventually (Ioi_mem_nhds hVp)
  have hk2 : ∀ᶠ v in 𝓝 t, K v ^ 2 = -(a*c)/(b*f)^2 := by
    filter_upwards [hUV,hnear] with v ⟨h1,h2,h3⟩ h4
    have eA : A v ^ 2 = U v := Real.sq_sqrt h1.le
    have eB : B v ^ 2 = V v := Real.sq_sqrt h2
    simp only [K,div_pow,mul_pow,eA,eB]
    field_simp [hb,hf,show U v ≠ 0 from h1.ne',show V v ≠ 0 from h4.ne']
    linear_combination h3
  have e := (hk.hasDerivAt.fun_pow 2).unique ((hasDerivAt_const t (-(a*c)/(b*f)^2)).congr_of_eventuallyEq hk2)
  have hdk : deriv K t = 0 := by simpa [hk0] using e
  exact hdk ▸ hk.hasDerivAt

private theorem regularized_cosecant_log {S C : ℝ → ℝ} {a b c d f t C' : ℝ}
    (ha : 0 < a) (hb : b ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0)
    (hcross : b*c+a*d=0)
    (hs : HasDerivAt S (-(S t*C t*f)) t) (hC : HasDerivAt C C' t)
    (hUV : ∀ᶠ v in 𝓝 t, 0 < a+b*S v ∧ 0 ≤ c+d*S v ∧
      (a+b*S v)*(c+d*S v) = -(a*c)*C v^2) :
    let U := fun v => a+b*S v
    let V := fun v => c+d*S v
    let z := fun v => V v/(2*c)
    HasDerivAt (fun v => -a/(2*b*f) * (C v * Real.sqrt (V v)) / Real.sqrt (U v) *
      realHypergeometric2F1 1 1 2 (z v)) (S t * Real.sqrt (V t) / Real.sqrt (U t)) t := by
  dsimp only
  let U := fun v => a+b*S v
  let V := fun v => c+d*S v
  let z := fun v => V v/(2*c)
  let A := fun v => Real.sqrt (U v)
  let B := fun v => Real.sqrt (V v)
  have zEq (v : ℝ) : 1-z v = U v/(2*a) := by
    dsimp only [z,U,V]
    field_simp [ha.ne',hc]
    linear_combination -(S v) * hcross
  obtain ⟨hU, hV, hUVt⟩ := hUV.self_of_nhds
  change 0 < U t at hU
  change 0 ≤ V t at hV
  have zLt : z t < 1 := sub_pos.mp (zEq t ▸ div_pos hU (mul_pos two_pos ha))
  have h1 : ¬IsNonpositiveInteger (1 : ℝ) := by
    rintro ⟨k,h⟩
    have hkn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  obtain ⟨F', hF, hFe⟩ := realHypergeometric2F1_deriv (a := 1) h1 (Or.inl zLt)
  rw [show (1 : ℝ)+1=2 by norm_num] at hF hFe
  have hFe' : z t * F' + realHypergeometric2F1 1 1 2 (z t) = (1-z t)⁻¹ := by
    simpa [Real.rpow_neg_one] using hFe
  have hu := (hs.const_mul b).const_add a
  have hv := (hs.const_mul d).const_add c
  have hz : HasDerivAt z (d * -(S t*C t*f) / (2*c)) t := hv.div_const _
  have hA : DifferentiableAt ℝ A t := hu.differentiableAt.sqrt hU.ne'
  have ha0 : A t ≠ 0 := (Real.sqrt_pos_of_pos hU).ne'
  by_cases hV0 : V t = 0
  · have hb0 : B t = 0 := by simp [B,hV0]
    have cot0 : C t = 0 := by
      rcases mul_eq_zero.mp (show -(a*c)*C t^2=0 by simpa [show c+d*S t=V t from rfl,hV0] using hUVt.symm) with h|h
      · exact False.elim ((neg_ne_zero.mpr (mul_ne_zero ha.ne' hc)) h)
      · exact Classical.byContradiction (fun hn => (pow_ne_zero 2 hn) h)
    have hB : ContinuousAt B t := Real.continuous_sqrt.continuousAt.comp hv.continuousAt
    have hD := ((hasDerivAt_mul_continuous_of_eq_zero hC hB cot0 hb0).const_mul (-a/(2*b*f))).fun_div hA.hasDerivAt ha0
    have h := hD.fun_mul (hF.comp t hz)
    simpa [B,A,U,V,z,cot0,hb0] using h
  · let K := fun v => a*c*C v/(b*f*A v*B v)
    have hVp : 0 < V t := lt_of_le_of_ne hV (Ne.symm hV0)
    have hb0 : B t ≠ 0 := (Real.sqrt_pos_of_pos hVp).ne'
    have hnear : ∀ᶠ v in 𝓝 t, 0 < V v := hv.continuousAt.eventually (Ioi_mem_nhds hVp)
    have hk' := constant_cosecant_log_factor ha.ne' hb hc hf hs hC hUV hVp
    have hG : HasDerivAt (fun v => z v * realHypergeometric2F1 1 1 2 (z v))
        (d * -(S t*C t*f) / (2*c) * (1-z t)⁻¹) t := by
      refine (hz.fun_mul (hF.comp t hz)).congr_deriv ?_
      change d * -(S t*C t*f)/(2*c) * _ + z t * (F' * (d * -(S t*C t*f)/(2*c))) = _
      rw [← hFe']
      simp only [Function.comp_apply]
      ring
    refine (((hk'.fun_mul hG).const_mul (-1)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hnear] with v h4
      have eB : B v ^ 2 = V v := Real.sq_sqrt h4.le
      have eB0 : B v ≠ 0 := (Real.sqrt_pos_of_pos h4).ne'
      symm
      change -1 * (K v * (z v * _)) = -a/(2*b*f)*(C v*B v)/A v*_
      simp only [K,z,← eB]
      field_simp [hb,hf,hc,eB0]
      rw [eB]
    · change -1 * (0 * _ + K t * (d * -(S t*C t*f) / (2*c) * (1-z t)⁻¹)) = S t * B t / A t
      have eB : B t ^ 2 = V t := Real.sq_sqrt hV
      rw [zEq]
      have hU0 : U t ≠ 0 := hU.ne'
      simp only [K,zero_mul,zero_add]
      have hh : U t * V t = -(a*c)*C t^2 := hUVt
      generalize U t = u at hh hU0 ⊢
      generalize V t = w at hh eB
      generalize B t = r at eB hb0 ⊢
      generalize A t = l at ha0 ⊢
      field_simp [hb,hf,hc,ha.ne',ha0,hb0,hU0]
      linear_combination S t * (-b*hh - b*u*eB + a*C t^2*hcross)

open OSR.Calculus OSR.FractionalPower

private theorem cosecant_root_data {a b c d e f t : ℝ}
    (hx : b * c + a * d = 0) (hq : a ^ 2 + -b ^ 2 = 0) (ha0 : a ≠ 0)
    (hsin : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0) :
    let θ := fun v => e + f * v
    let S := fun v => RealFunctions.csc (θ v)
    let C := fun v => Real.cot (θ v)
    HasDerivAt S (-(S t * C t * f)) t ∧
      HasDerivAt C (-f / Real.sin (θ t) ^ 2) t ∧
      ∀ᶠ v in 𝓝 t, (a + b * S v) * (c + d * S v) = -(a * c) * C v ^ 2 := by
  let θ := fun v => e + f * v
  let S := fun v => RealFunctions.csc (θ v)
  let C := fun v => Real.cot (θ v)
  let U := fun v => a + b * S v
  let V := fun v => c + d * S v
  have hl : HasDerivAt θ f t := by simpa [θ] using ((hasDerivAt_id' t).const_mul f).const_add e
  have hs : HasDerivAt S (-(S t*C t*f)) t := by
    refine ((hl.sin.fun_inv hsin.self_of_nhds).congr_of_eventuallyEq (.of_forall ?_)).congr_deriv ?_
    · simp [S,RealFunctions.csc,one_div]
    · simp [S,C,RealFunctions.csc,Real.cot_eq_cos_div_sin,div_eq_mul_inv]
      ring
  have hk := hasDerivAt_real_cot_comp hl hsin.self_of_nhds
  have hbd : b*d = -(a*c) := by
    apply mul_left_cancel₀ ha0
    linear_combination b * hx + c * hq
  have hp : ∀ᶠ v in 𝓝 t, U v * V v = -(a*c) * C v^2 := by
    filter_upwards [hsin] with v hv
    change Real.sin (θ v) ≠ 0 at hv

    have htrig : S v^2 = 1+C v^2 := by
      simp only [S,C,RealFunctions.csc,Real.cot_eq_cos_div_sin]
      field_simp [hv]
      linear_combination -(Real.sin_sq_add_cos_sq (θ v))
    simp only [U,V]
    linear_combination S v * hx + S v^2*hbd - a*c*htrig
  exact ⟨hs, hk, hp⟩

@[expose] public section

def cosecantRegularizedLogResult : Expr :=
  let a := Expr.var "a"
  let b := Expr.var "b"
  let c := Expr.var "c"
  let d := Expr.var "d"
  let f := Expr.var "f"
  let θ := Expr.app2 .add (.var "e") (.app2 .mul f (.var "x"))
  let s := Expr.app1 .csc θ
  let u := Expr.app2 .add a (.app2 .mul b s)
  let v := Expr.app2 .add c (.app2 .mul d s)
  let z := Expr.app2 .div v (.app2 .mul (.int 2) c)
  let k := Expr.app2 .div (.app1 .neg a) (.app2 .mul (.app2 .mul (.int 2) b) f)
  .app2 .mul (.app2 .div (.app2 .mul k (.app2 .mul (.app1 .cot θ) (.app2 .root v (.int 2))))
    (.app2 .root u (.int 2))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [.int 1, .int 1, .int 2, z]))

/-- For `a > 0`, the `₂F₁` form remains differentiable even where `c + d csc θ = 0`. -/
def rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormRegularized : CalculusRule :=
  { rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm with
    id := "integration.rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormRegularized"
    conditions := rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.conditions ++ [.gt (.var "a") (.int 0)]
    result := cosecantRegularizedLogResult }

def cosecantLogAbsResult : Expr :=
  let a := Expr.var "a"
  let b := Expr.var "b"
  let c := Expr.var "c"
  let d := Expr.var "d"
  let f := Expr.var "f"
  let θ := Expr.app2 .add (.var "e") (.app2 .mul f (.var "x"))
  let s := Expr.app1 .csc θ
  let u := Expr.app2 .add a (.app2 .mul b s)
  let v := Expr.app2 .add c (.app2 .mul d s)
  let L := Expr.app1 .ln (.app1 .abs (.app2 .div u a))
  let num := Expr.app2 .mul (.app2 .mul a c) (.app1 .cot θ)
  let den := Expr.app2 .mul (.app2 .mul (.app2 .mul b f) (.app2 .root u (.int 2))) (.app2 .root v (.int 2))
  .app2 .mul (.app2 .div num den) L

/-- For `a < 0`, the logarithmic form uses the absolute value of its argument. -/
def rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs : CalculusRule :=
  { rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm with
    id := "integration.rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs"
    conditions := rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm.conditions ++ [.gt (.int 0) (.var "a")]
    result := cosecantLogAbsResult }

noncomputable def rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormRegularized.heads : List HeadSemantics :=
  [Heads.hypergeometric2F1]

theorem rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormRegularized_holds_real :
    rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormRegularized.HoldsForAllExponentsWithHeads
      rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormRegularized.heads .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (List.mem_singleton_self _) hE
  intro env hcs t hF
  simp [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormRegularized,rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm,cosecantRegularizedLogResult,
    Toolkit.productExpression,Toolkit.sumExpression,rootExpression,powerExpression,integerExpression,variableExpression,
    ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,evalArgumentsWithPowers,DefinedArgumentsWithPowers,
    K.pow_neg_one,K.pow_two,H.head,H.dom,FieldInterpretation.withHeadInterpretation,FieldInterpretation.real,
    intValue?_two_real,intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hx,hq,hf,hc,hd,ha0,hb,ha⟩ := hcs
  let θ := fun v : ℝ => e+f*v
  let S := fun v => RealFunctions.csc (θ v)
  let C := fun v => Real.cot (θ v)
  let U := fun v => a+b*S v
  let V := fun v => c+d*S v
  have hsin : ∀ᶠ v in 𝓝 t, Real.sin (θ v) ≠ 0 := hF.1.1
  have hU : ∀ᶠ v in 𝓝 t, 0 < U v := by
    filter_upwards [hF.2.1.2,hF.2.2] with v h₁ h₂
    exact lt_of_le_of_ne h₁ (fun h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h₂ (by simp [U,S,θ,← h]))
  have hV : ∀ᶠ v in 𝓝 t, 0 ≤ V v := hF.1.2
  obtain ⟨hs, hk, hp⟩ := cosecant_root_data hx hq ha0 hsin
  have hhead (z : ℝ) : E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [1,1,2,z] = realHypergeometric2F1 1 1 2 z :=
    H.head 1 1 2 z
  have hdom (z : ℝ) : E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [1,1,2,z] ↔
      Hypergeometric2F1Domain (· < 1) 1 1 2 z := H.dom 1 1 2 z
  refine ⟨⟨⟨⟨⟨hb,hf⟩,hsin,hV⟩,hF.2.1,hU.mono (fun v hv => (Real.sqrt_pos_of_pos hv).ne')⟩,
    ⟨hsin,hc⟩,?_⟩, ?_⟩
  · filter_upwards [hU] with v hu
    have hR : V v/(2*c) < 1 := by
      apply sub_pos.mp
      have e : 1-V v/(2*c) = U v/(2*a) := by
        simp only [U,V]
        field_simp [ha0,hc]
        linear_combination -(S v)*hx
      rw [e]
      exact div_pos hu (mul_pos two_pos ha)
    apply (hdom _).2
    refine .inl ⟨by norm_num, ?_, .inl hR⟩
    rintro ⟨k,hk⟩
    have hkn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  · have hD := regularized_cosecant_log ha hb hc hf hx hs hk (by
      filter_upwards [hU,hV,hp] with v hU hV hp using ⟨hU,hV,hp⟩)
    simpa [S,C,θ,hhead,div_eq_mul_inv] using hD

def rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs.heads : List HeadSemantics := []

theorem rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs_holds_real :
    rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs.HoldsForAllExponentsWithHeads
      rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs.heads], fun E _ => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  intro env hcs t hF
  simp [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs,rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm,cosecantLogAbsResult,
    Toolkit.productExpression,Toolkit.sumExpression,rootExpression,powerExpression,integerExpression,variableExpression,
    ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,evalArgumentsWithPowers,DefinedArgumentsWithPowers,
    K.pow_neg_one,K.pow_two,FieldInterpretation.withHeadInterpretation,FieldInterpretation.real,
    intValue?_two_real,intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hx,hq,hf,hc,hd,ha0,hb,ha⟩ := hcs
  let θ := fun v : ℝ => e+f*v
  let S := fun v => RealFunctions.csc (θ v)
  let C := fun v => Real.cot (θ v)
  let U := fun v => a+b*S v
  let V := fun v => c+d*S v
  have hsin : ∀ᶠ v in 𝓝 t, Real.sin (θ v) ≠ 0 := hF.1.1
  have hU : ∀ᶠ v in 𝓝 t, 0 < U v := by
    filter_upwards [hF.2.1.2,hF.2.2] with v h₁ h₂
    exact lt_of_le_of_ne h₁ (fun h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h₂ (by simp [U,S,θ,← h]))
  have hV : ∀ᶠ v in 𝓝 t, 0 ≤ V v := hF.1.2
  obtain ⟨hs, hk, hp⟩ := cosecant_root_data hx hq ha0 hsin
  have hVpos : ∀ᶠ v in 𝓝 t, 0 < V v := by
    filter_upwards [hU,hV] with v hu hv
    have e : V v/c = 2-U v/a := by
      simp only [U,V]
      field_simp [ha0,hc]
      linear_combination (S v)*hx
    have hV0 : V v ≠ 0 := fun h => by
      have h' := div_neg_of_pos_of_neg hu ha
      rw [h,zero_div] at e
      linarith
    exact lt_of_le_of_ne hv (Ne.symm hV0)
  have u0 : U t ≠ 0 := hU.self_of_nhds.ne'
  have a0 : Real.sqrt (U t) ≠ 0 := (Real.sqrt_pos_of_pos hU.self_of_nhds).ne'
  have b0 : Real.sqrt (V t) ≠ 0 := (Real.sqrt_pos_of_pos hVpos.self_of_nhds).ne'
  have K' := constant_cosecant_log_factor ha0 hb hc hf hs hk (by
    filter_upwards [hU,hV,hp] with v hU hV hp using ⟨hU,hV,hp⟩) hVpos.self_of_nhds
  have hl := ((hs.const_mul b).const_add a).div_const a
  have hLog := (Real.hasDerivAt_log (div_ne_zero u0 ha0)).comp t hl
  refine ⟨?_, ?_⟩
  · exact ⟨⟨hsin,⟨hF.2.1,hsin,hV⟩,⟨⟨hb,hf⟩,hU.mono (fun _ h => (Real.sqrt_pos_of_pos h).ne')⟩,
        hVpos.mono (fun _ h => (Real.sqrt_pos_of_pos h).ne')⟩,
      ⟨hsin,ha0⟩,hU.mono (fun _ h => h.ne'),ha0⟩
  · refine ((K'.fun_mul hLog).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
    · simp [S,C,θ,U,V,Real.log_abs]
    · change 0 * _ + (a*c*C t/(b*f*Real.sqrt (U t)*Real.sqrt (V t))) *
        ((U t/a)⁻¹ * (b * -(S t*C t*f) / a)) = S t * Real.sqrt (V t) * (Real.sqrt (U t))⁻¹
      have ev : Real.sqrt (V t)^2 = V t := Real.sq_sqrt hV.self_of_nhds
      have ep : U t * V t = -(a*c)*C t^2 := hp.self_of_nhds
      generalize U t = u at u0 a0 ep ⊢
      generalize V t = v at ev b0 ep
      generalize Real.sqrt u = A at a0 ⊢
      generalize Real.sqrt v = B at b0 ev ⊢
      simp only [zero_mul,zero_add]
      field_simp [ha0,hb,hf,u0,a0,b0]
      linear_combination -S t * ep - S t * u * ev

/-- At the turning point `e = π/2`, `x = 0`, the numerator radical can vanish.
The integrand is still defined nearby, and the real theorem applies there. -/
theorem rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormRegularized_instance :
    let R := rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormRegularized
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 2 else if s = "c" then -1 else 1
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) R.body := by
  dsimp only
  have K := PowerDerivativeLaws.real
  constructor
  · norm_num [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormRegularized,
      rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm,
      Toolkit.productExpression,Toolkit.sumExpression,powerExpression,integerExpression,variableExpression,
      ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,K.pow_two,FieldInterpretation.real]
  · have h : ContinuousAt (fun v : ℝ => Real.sin (Real.pi / 2 + v)) 0 := by fun_prop
    have hp : ∀ᶠ v : ℝ in 𝓝 0, 0 < Real.sin (Real.pi / 2 + v) :=
      h.eventually (Ioi_mem_nhds (by simp))
    filter_upwards [hp] with v hv
    have hi : 1 ≤ (Real.sin (Real.pi / 2 + v))⁻¹ := (one_le_inv₀ hv).2 (Real.sin_le_one _)
    have hu : 0 < 1 + (Real.sin (Real.pi / 2 + v))⁻¹ := by linarith
    have hV : 0 ≤ -1 + (Real.sin (Real.pi / 2 + v))⁻¹ := by linarith
    simp [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormRegularized,
      rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm,
      Toolkit.productExpression,Toolkit.sumExpression,rootExpression,powerExpression,integerExpression,variableExpression,
      DefinedWithPowers,evalWithPowers,K.pow_neg_one,FieldInterpretation.real,intValue?_two_real,intValue?_neg_one_real,
      RealFunctions.csc,one_div,hv.ne',hu.le,hV,(Real.sqrt_pos_of_pos hu).ne']

/-- With `a = -1`, `b = c = d = f = 1`, `e = π/6`, and `x = 0`, the two radicands are
`1` and `3`. The absolute value makes the logarithm well-defined on this branch. -/
theorem rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs_instance :
    let R := rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 6 else if s = "a" then -1 else 1
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) R.body := by
  dsimp only
  have K := PowerDerivativeLaws.real
  constructor
  · norm_num [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs,
      rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm,
      Toolkit.productExpression,Toolkit.sumExpression,powerExpression,integerExpression,variableExpression,
      ConditionHoldsWithPowers,DefinedWithPowers,evalWithPowers,K.pow_two,FieldInterpretation.real]
  · have h : ContinuousAt (fun v : ℝ => Real.sin (Real.pi / 6 + v)) 0 := by fun_prop
    have hs : ∀ᶠ v : ℝ in 𝓝 0, Real.sin (Real.pi / 6 + v) ∈ Set.Ioo 0 1 :=
      h.eventually (Ioo_mem_nhds (by norm_num [Real.sin_pi_div_six]) (by norm_num [Real.sin_pi_div_six]))
    filter_upwards [hs] with v ⟨hp, hlt⟩
    have hi : 1 < (Real.sin (Real.pi / 6 + v))⁻¹ := (one_lt_inv₀ hp).2 hlt
    have hu : 0 < -1 + (Real.sin (Real.pi / 6 + v))⁻¹ := by linarith
    have hV : 0 ≤ 1 + (Real.sin (Real.pi / 6 + v))⁻¹ := by linarith
    simp [rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormLogAbs,
      rubi04_05_02_02Rule003CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm,
      Toolkit.productExpression,Toolkit.sumExpression,rootExpression,powerExpression,integerExpression,variableExpression,
      DefinedWithPowers,evalWithPowers,K.pow_neg_one,FieldInterpretation.real,intValue?_two_real,intValue?_neg_one_real,
      RealFunctions.csc,one_div,hp.ne',hu.le,hV,(Real.sqrt_pos_of_pos hu).ne']

end


end OSR.Rubi
