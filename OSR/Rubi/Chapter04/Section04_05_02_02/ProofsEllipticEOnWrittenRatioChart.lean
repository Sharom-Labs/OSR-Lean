module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.ProofsEllipticFOnWrittenRatioChart
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules024To033
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.EllipticRatioExteriorChart
import OSR.Rubi.Stated.Common
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticRatio
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! The real secant and cosecant elliptic E primitives on their common exterior ratio chart. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The written real elliptic E form on its exterior ratio chart. -/
def rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart : CalculusRule := { rubi04_05_02_02Rule045FourTrigPowersClosedForm with
  id := "integration.rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:45"
  offCutReal := exteriorRatioCuts true
  conditions := [.ne (.var "f") (.int 0), .eq (.var "A") (.var "B")] ++ exteriorRatioConditions }

def rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart.heads : List HeadSemantics := [Heads.ellipticE]

private theorem exteriorRatio045_witness (E : HeadInterpretation ℝ) (env : String → ℝ)
    (hc : ∀ c ∈ rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) :
    ∃ t, ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v)
      (undefinedOnBranchCutsOf rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart.body rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart.offCutReal) := by
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart,exteriorRatioConditions,ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at hc
  obtain ⟨hf,hAB,hchart⟩ := hc
  have hparam : ExteriorRatioChart (env "a") (env "b") (env "c") (env "d") := by
    exact exteriorRatioChart_of_conditions (by simpa [sub_eq_add_neg] using hchart)
  obtain ⟨t,ht⟩ := exteriorRatioChart_near_trig (e := env "e") hparam hf true
  refine ⟨t, ht.mono fun w ⟨hs,hc,hR⟩ => ?_⟩
  have hr := hR.rho
  have hU := hR.P
  have hV := hR.Q
  have h1 := hR.r1
  have h2 := hR.r2
  have hP0 := hR.add_ne_zero_of_numerator
  have hM0 := hR.sub_ne_zero_of_numerator
  simp [firstEllipticRadicandValue, secondEllipticRadicandValue,sub_eq_add_neg,neg_mul] at h1 h2
  simp only [Bool.false_eq_true, ite_false, ite_true] at hU hV
  have hV0 := hV.ne'
  have hVroot0 := (Real.sqrt_pos.2 hV).ne'
  have hUroot0 := (Real.sqrt_pos.2 hU).ne'
  refine (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_,?_⟩
  · simp [rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart,rubi04_05_02_02Rule045FourTrigPowersClosedForm, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
      hs,hc,hU.le,hV.le,hVroot0,hUroot0, K.pow_neg_one, K.pow_two]
    exact ⟨.inr (.inl hV), .inl (by rw [pow_three_halves_real]; exact ne_of_gt (by positivity))⟩
  · intro z hz
    change z ∈ exteriorRatioCuts true at hz
    simp only [exteriorRatioCuts, Bool.false_eq_true, ite_false, ite_true,
      List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
        rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart,rubi04_05_02_02Rule045FourTrigPowersClosedForm, intValue?_neg_one_real, K.pow_neg_one, K.pow_two, hs,hc,hU,hV,hV0,h1,h2,hP0,hM0,neg_mul]
    · have h2' := neg_pos.mpr h2
      rw [← neg_mul, ← neg_mul, neg_add_rev, neg_neg] at h2'
      exact h2'
    · exact sq_pos_of_ne_zero hs

set_option maxHeartbeats 1700000 in
theorem rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart_holds_real : rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart.heads .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => ⟨?_,?_⟩⟩
  · intro env hc _
    exact exteriorRatio045_witness E env hc
  · intro env hcs t hF
    have K := PowerDerivativeLaws.realWithHeads E
    have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
      (EllipticEHeadHasItsMeaning.real hE).val
    have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
      (EllipticEHeadHasItsMeaning.real hE).dom
    have h := hF.mono fun _ hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv
    have hF := h.mono fun _ hv => hv.1
    have hchart := h.mono fun _ hv => hv.2
    simp [rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart,rubi04_05_02_02Rule045FourTrigPowersClosedForm,exteriorRatioConditions, exteriorRatioCuts, CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf,
      ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE, K.pow_two, K.pow_neg_one,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real] at hcs hF hchart ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "A" = A, env "B" = B at *
    obtain ⟨f0,hAB,hchart'⟩ := hcs
    have hn : b*c + -(a*d) ≠ 0 := by
      intro he
      exact hchart'.2.2.1.1 he
    have hρ : 0 < (c+d)*(a+b)⁻¹ := by
      have hpos := hchart'.1
      rcases mul_pos_iff.1 hpos with h | h
      · exact mul_pos h.1 (inv_pos.2 h.2)
      · exact mul_pos_of_neg_of_neg h.1 (inv_lt_zero.2 h.2)
    have ok : ∀ᶠ v in 𝓝 t, RatioIsAdmissible a b c d (RealFunctions.sec (e + f * v)) := by
      filter_upwards [hchart.1.2,hchart.2.1.2,hchart.2.2.1.2,hchart.2.2.2.1.2] with v hU hV h1 h2
      exact ⟨hρ,hU,hV,h1,by rw [← neg_mul, ← neg_mul, neg_add_rev, neg_neg]; exact h2⟩
    have hsin : ∀ᶠ v in 𝓝 t, Real.sin (e+f*v) ≠ 0 := hchart.2.2.2.2.mono fun v hv => fun hz => by simp [hz] at hv
    have hcos : ∀ᶠ v in 𝓝 t, Real.cos (e+f*v) ≠ 0 := hchart.1.1
    have hC : ∀ᶠ v in 𝓝 t, Real.tan (e+f*v) ≠ 0 := by
      filter_upwards [hsin,hcos] with v hs hc using tan_ne hs hc
    have hS0 := hcos
    have hk := hS0.mono fun v hv => hasDerivAt_sec_of_linear (t := v) (e := e) (f := f) hv
    have e1 : ∀ (s : ℝ), (b * c + -(a * d)) * (1 + -s) * ((c + d * s)⁻¹ * (a + b)⁻¹) = firstEllipticRadicandValue a b c d
        s := fun s => by
      unfold firstEllipticRadicandValue; ring
    have e2 : ∀ (s : ℝ), (a * d + -(b * c)) * (1 + s) * ((c + d * s)⁻¹ * (a + -b)⁻¹) = secondEllipticRadicandValue a b c d
        s := fun s => by
      unfold secondEllipticRadicandValue; ring
    have e3 : ∀ (s : ℝ), √((c + d) * (a + b)⁻¹) * √(a + b * s) * (√(c + d * s))⁻¹ = sineOfEllipticAmplitude a b c d s
        := fun s => by
      rfl
    have e4 : (a + b) * (c + -d) * ((c + d)⁻¹ * (a + -b)⁻¹) = ellipticParameterOfRatio a b c d := by
      unfold ellipticParameterOfRatio
      simp only [mul_inv]; ring
    have h' : ∀ᶠ v in 𝓝 t, 0 < a + b * RealFunctions.sec (e + f * v) ∧
        0 < c + d * RealFunctions.sec (e + f * v) ∧
        Real.tan (e + f * v) ≠ 0 ∧
        0 < (b * c + -(a * d)) * (1 + -RealFunctions.sec (e + f * v)) * ((c + d * RealFunctions.sec (e + f * v))⁻¹ * (a +
            b)⁻¹) ∧
        0 < (a * d + -(b * c)) * (1 + RealFunctions.sec (e + f * v)) * ((c + d * RealFunctions.sec (e + f * v))⁻¹ * (a +
            -b)⁻¹) ∧
        -1 ≤ √((c + d) * (a + b)⁻¹) * √(a + b * RealFunctions.sec (e + f * v)) * (√(c + d * RealFunctions.sec (e + f *
            v)))⁻¹ ∧
        √((c + d) * (a + b)⁻¹) * √(a + b * RealFunctions.sec (e + f * v)) * (√(c + d * RealFunctions.sec (e + f * v)))⁻¹ ≤ 1
            ∧
        Heads.RealEllipticEDomain (Real.arcsin (√((c + d) * (a + b)⁻¹) * √(a + b * RealFunctions.sec (e + f * v))
            * (√(c + d * RealFunctions.sec (e + f * v)))⁻¹)) ((a + b) * (c + -d) * ((c + d)⁻¹ * (a + -b)⁻¹)) ∧
        Real.cos (e + f * v) ≠ 0 := by
      filter_upwards [ok, hC, hS0] with v hv hc hs
      exact ⟨hv.P,
        hv.Q,
        hc,
        by rw [e1 _]; exact hv.r1,
        by rw [e2 _]; exact hv.r2,
        by rw [e3 _]; exact hv.sineOfEllipticAmplitude_mem_Icc.1,
        by rw [e3 _]; exact hv.sineOfEllipticAmplitude_mem_Icc.2,
        by rw [e3 _, e4]; exact hv.realEllipticEDomain,
        hs⟩
    have u1 := ok.self_of_nhds.add_ne_zero_of_numerator
    have u2 := ok.self_of_nhds.sub_ne_zero_of_numerator
    have u3 := ok.self_of_nhds.cd
    have u4 := ok.self_of_nhds.rho
    refine ⟨by ell_dom h', ?_⟩
    have main := (hasDerivAt_ellipticE_of_ratio (C := fun v => Real.tan (e + f * v)) (ε := (-1)) hk.self_of_nhds
      (continuousAt_tan_linear hS0.self_of_nhds) hC.self_of_nhds (fun v h => tan_sq_eq_neg_one_sub_sec_sq h) (by norm_num) ok).const_mul
        (-(2 * A * (a + -b) * (√((c + d) * (a + b)⁻¹))⁻¹ * (((b * c + -(a * d)) ^ 2)⁻¹ * f⁻¹)))
    refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [ok, hC, hS0] with v hv hc hs
      have q0 := hv.Q
      rw [e1 _, e2 _, e3 _, e4]
      have h1 := hv.one_add_div_sqrt_secondEllipticRadicandValue hn
      have h2 : ∀ x y z w g : ℝ, 2 * A * (1 + RealFunctions.sec (e + f * v)) * x * ((√(secondEllipticRadicandValue a b c d (RealFunctions.sec (e
          + f * v))))⁻¹ * y) * g =
          2 * A * ((1 + RealFunctions.sec (e + f * v)) * (√(secondEllipticRadicandValue a b c d (RealFunctions.sec (e + f * v))))⁻¹) * x * y * g
              := fun x y z w g => by ring
      rw [h2 _ _ 0 0, h1]
      simp only [ellipticRatioAlgebraicFactor, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
      generalize √(firstEllipticRadicandValue a b c d (RealFunctions.sec (e + f * v))) = X
      generalize √(secondEllipticRadicandValue a b c d (RealFunctions.sec (e + f * v))) = Y
      generalize Heads.realEllipticE _ _ = Z
      have c1 := (sin_ne_zero_and_cos_ne_zero_of_tan hc).1
      field_simp
    · have ht := ok.self_of_nhds
      have c1 := hC.self_of_nhds
      have s0 := hS0.self_of_nhds
      have k0 := sec_ne s0
      have q0 := ht.Q
      have p0 := ht.P
      have r0 := Real.sqrt_pos.2 ht.rho
      have r1 := Real.sqrt_pos.2 p0
      have r2 := Real.sqrt_pos.2 q0
      have q1 := Real.sq_sqrt p0.le
      have q2 := Real.sq_sqrt q0.le
      have hAB : A = B := by hyp
      simp only [sineOfEllipticAmplitude, secondEllipticRadicandValue, pow_three_halves_real]
      generalize RealFunctions.sec (e + f * t) = s at *
      generalize Real.tan (e + f * t) = C at *
      subst hAB
      generalize √(a + b * s) = X at *
      generalize √(c + d * s) = Y at *
      rw [← q2]
      rw [← q1]
      have d1 : a * d + -(b * c) = -(b * c + -(a * d)) := by ring
      have d2 : d * a + -(c * b) = -(b * c + -(a * d)) := by ring
      generalize b * c + -(a * d) = D at *
      generalize √(_ * _) = Z at *
      field_simp

/-- An exact instance outside the former sign and discriminant region. -/
theorem rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart_instance :
    let R := rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart
    let E : HeadInterpretation ℝ := .none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then (2) else if s = "b" then (-1) else
      if s = "c" then (2) else if s = "d" then (1) else if s = "f" ∨ s = "A" ∨ s = "B" then 1 else 0
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∃ t, ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v)
        (undefinedOnBranchCutsOf R.body R.offCutReal) := by
  dsimp only
  have hc : ∀ c ∈ rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation .none) (PowerExtension.realWithHeads .none)
        (fun s => if s = "a" then (2) else if s = "b" then (-1) else if s = "c" then (2) else
          if s = "d" then (1) else if s = "f" ∨ s = "A" ∨ s = "B" then 1 else 0) c := by
    norm_num [rubi04_05_02_02Rule045FourTrigPowersClosedFormOnWrittenRatioChart, exteriorRatioConditions, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  exact ⟨hc, exteriorRatio045_witness .none _ hc⟩

/-- The written real elliptic E form on its exterior ratio chart. -/
def rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart : CalculusRule := { rubi04_05_02_02Rule046FourTrigPowersClosedForm with
  id := "integration.rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:46"
  offCutReal := exteriorRatioCuts false
  conditions := [.ne (.var "f") (.int 0), .eq (.var "A") (.var "B")] ++ exteriorRatioConditions }

def rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart.heads : List HeadSemantics := [Heads.ellipticE]

private theorem exteriorRatio046_witness (E : HeadInterpretation ℝ) (env : String → ℝ)
    (hc : ∀ c ∈ rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) :
    ∃ t, ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v)
      (undefinedOnBranchCutsOf rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart.body rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart.offCutReal) := by
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart,exteriorRatioConditions,ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at hc
  obtain ⟨hf,hAB,hchart⟩ := hc
  have hparam : ExteriorRatioChart (env "a") (env "b") (env "c") (env "d") := by
    exact exteriorRatioChart_of_conditions (by simpa [sub_eq_add_neg] using hchart)
  obtain ⟨t,ht⟩ := exteriorRatioChart_near_trig (e := env "e") hparam hf false
  refine ⟨t, ht.mono fun w ⟨hs,hc,hR⟩ => ?_⟩
  have hr := hR.rho
  have hU := hR.P
  have hV := hR.Q
  have h1 := hR.r1
  have h2 := hR.r2
  have hP0 := hR.add_ne_zero_of_numerator
  have hM0 := hR.sub_ne_zero_of_numerator
  simp [firstEllipticRadicandValue, secondEllipticRadicandValue,sub_eq_add_neg,neg_mul] at h1 h2
  simp only [Bool.false_eq_true, ite_false, ite_true] at hU hV
  have hV0 := hV.ne'
  have hVroot0 := (Real.sqrt_pos.2 hV).ne'
  have hUroot0 := (Real.sqrt_pos.2 hU).ne'
  refine (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_,?_⟩
  · simp [rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart,rubi04_05_02_02Rule046FourTrigPowersClosedForm, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
      hs,hc,hU.le,hV.le,hVroot0,hUroot0, K.pow_neg_one, K.pow_two]
    exact ⟨.inr (.inl hV), .inl (by rw [pow_three_halves_real]; exact ne_of_gt (by positivity))⟩
  · intro z hz
    change z ∈ exteriorRatioCuts false at hz
    simp only [exteriorRatioCuts, Bool.false_eq_true, ite_false, ite_true,
      List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
        rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart,rubi04_05_02_02Rule046FourTrigPowersClosedForm, intValue?_neg_one_real, K.pow_neg_one, K.pow_two, hs,hc,hU,hV,hV0,h1,h2,hP0,hM0,neg_mul]
    · have h2' := neg_pos.mpr h2
      rw [← neg_mul, ← neg_mul, neg_add_rev, neg_neg] at h2'
      exact h2'
    · exact sq_pos_of_ne_zero hc

set_option maxHeartbeats 1700000 in
theorem rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart_holds_real : rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart.heads .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => ⟨?_,?_⟩⟩
  · intro env hc _
    exact exteriorRatio046_witness E env hc
  · intro env hcs t hF
    have K := PowerDerivativeLaws.realWithHeads E
    have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
      (EllipticEHeadHasItsMeaning.real hE).val
    have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
      (EllipticEHeadHasItsMeaning.real hE).dom
    have h := hF.mono fun _ hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv
    have hF := h.mono fun _ hv => hv.1
    have hchart := h.mono fun _ hv => hv.2
    simp [rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart,rubi04_05_02_02Rule046FourTrigPowersClosedForm,exteriorRatioConditions, exteriorRatioCuts, CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf,
      ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE, K.pow_two, K.pow_neg_one,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real] at hcs hF hchart ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "A" = A, env "B" = B at *
    obtain ⟨f0,hAB,hchart'⟩ := hcs
    have hn : b*c + -(a*d) ≠ 0 := by
      intro he
      exact hchart'.2.2.1.1 he
    have hρ : 0 < (c+d)*(a+b)⁻¹ := by
      have hpos := hchart'.1
      rcases mul_pos_iff.1 hpos with h | h
      · exact mul_pos h.1 (inv_pos.2 h.2)
      · exact mul_pos_of_neg_of_neg h.1 (inv_lt_zero.2 h.2)
    have ok : ∀ᶠ v in 𝓝 t, RatioIsAdmissible a b c d (RealFunctions.csc (e + f * v)) := by
      filter_upwards [hchart.1.2,hchart.2.1.2,hchart.2.2.1.2,hchart.2.2.2.1.2] with v hU hV h1 h2
      exact ⟨hρ,hU,hV,h1,by rw [← neg_mul, ← neg_mul, neg_add_rev, neg_neg]; exact h2⟩
    have hsin : ∀ᶠ v in 𝓝 t, Real.sin (e+f*v) ≠ 0 := hchart.1.1
    have hcos : ∀ᶠ v in 𝓝 t, Real.cos (e+f*v) ≠ 0 := hchart.2.2.2.2.mono fun v hv => fun hz => by simp [hz] at hv
    have hC : ∀ᶠ v in 𝓝 t, Real.cot (e+f*v) ≠ 0 := by
      filter_upwards [hsin,hcos] with v hs hc using cot_ne hs hc
    have hS0 := hsin
    have hk := hS0.mono fun v hv => (show HasDerivAt (fun x => RealFunctions.csc (e+f*x))
      (-(RealFunctions.csc (e+f*v)*Real.cot (e+f*v)*f)) v from by
      exact hasDerivAt_csc_of_linear hv)
    have e1 : ∀ (s : ℝ), (b * c + -(a * d)) * (1 + -s) * ((c + d * s)⁻¹ * (a + b)⁻¹) = firstEllipticRadicandValue a b c d
        s := fun s => by
      unfold firstEllipticRadicandValue; ring
    have e2 : ∀ (s : ℝ), (a * d + -(b * c)) * (1 + s) * ((c + d * s)⁻¹ * (a + -b)⁻¹) = secondEllipticRadicandValue a b c d
        s := fun s => by
      unfold secondEllipticRadicandValue; ring
    have e3 : ∀ (s : ℝ), √((c + d) * (a + b)⁻¹) * √(a + b * s) * (√(c + d * s))⁻¹ = sineOfEllipticAmplitude a b c d s
        := fun s => by
      rfl
    have e4 : (a + b) * (c + -d) * ((c + d)⁻¹ * (a + -b)⁻¹) = ellipticParameterOfRatio a b c d := by
      unfold ellipticParameterOfRatio
      simp only [mul_inv]; ring
    have h' : ∀ᶠ v in 𝓝 t, 0 < a + b * RealFunctions.csc (e + f * v) ∧
        0 < c + d * RealFunctions.csc (e + f * v) ∧
        Real.cot (e + f * v) ≠ 0 ∧
        0 < (b * c + -(a * d)) * (1 + -RealFunctions.csc (e + f * v)) * ((c + d * RealFunctions.csc (e + f * v))⁻¹ * (a +
            b)⁻¹) ∧
        0 < (a * d + -(b * c)) * (1 + RealFunctions.csc (e + f * v)) * ((c + d * RealFunctions.csc (e + f * v))⁻¹ * (a +
            -b)⁻¹) ∧
        -1 ≤ √((c + d) * (a + b)⁻¹) * √(a + b * RealFunctions.csc (e + f * v)) * (√(c + d * RealFunctions.csc (e + f *
            v)))⁻¹ ∧
        √((c + d) * (a + b)⁻¹) * √(a + b * RealFunctions.csc (e + f * v)) * (√(c + d * RealFunctions.csc (e + f * v)))⁻¹ ≤ 1
            ∧
        Heads.RealEllipticEDomain (Real.arcsin (√((c + d) * (a + b)⁻¹) * √(a + b * RealFunctions.csc (e + f * v))
            * (√(c + d * RealFunctions.csc (e + f * v)))⁻¹)) ((a + b) * (c + -d) * ((c + d)⁻¹ * (a + -b)⁻¹)) ∧
        Real.sin (e + f * v) ≠ 0 := by
      filter_upwards [ok, hC, hS0] with v hv hc hs
      exact ⟨hv.P,
        hv.Q,
        hc,
        by rw [e1 _]; exact hv.r1,
        by rw [e2 _]; exact hv.r2,
        by rw [e3 _]; exact hv.sineOfEllipticAmplitude_mem_Icc.1,
        by rw [e3 _]; exact hv.sineOfEllipticAmplitude_mem_Icc.2,
        by rw [e3 _, e4]; exact hv.realEllipticEDomain,
        hs⟩
    have u1 := ok.self_of_nhds.add_ne_zero_of_numerator
    have u2 := ok.self_of_nhds.sub_ne_zero_of_numerator
    have u3 := ok.self_of_nhds.cd
    have u4 := ok.self_of_nhds.rho
    refine ⟨by ell_dom h', ?_⟩
    have main := (hasDerivAt_ellipticE_of_ratio (C := fun v => Real.cot (e + f * v)) (ε := (-1)) hk.self_of_nhds
      (continuousAt_cot_linear hS0.self_of_nhds) hC.self_of_nhds (fun v h => cot_sq_eq_neg_one_sub_csc_sq h) (by norm_num) ok).const_mul
        (2 * A * (a + -b) * (√((c + d) * (a + b)⁻¹))⁻¹ * (((b * c + -(a * d)) ^ 2)⁻¹ * f⁻¹))
    refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [ok, hC, hS0] with v hv hc hs
      have q0 := hv.Q
      rw [e1 _, e2 _, e3 _, e4]
      have h1 := hv.one_add_div_sqrt_secondEllipticRadicandValue hn
      have h2 : ∀ x y z w g : ℝ, 2 * A * (1 + RealFunctions.csc (e + f * v)) * x * ((√(secondEllipticRadicandValue a b c d (RealFunctions.csc (e
          + f * v))))⁻¹ * y) * g =
          2 * A * ((1 + RealFunctions.csc (e + f * v)) * (√(secondEllipticRadicandValue a b c d (RealFunctions.csc (e + f * v))))⁻¹) * x * y * g
              := fun x y z w g => by ring
      rw [h2 _ _ 0 0, h1]
      simp only [ellipticRatioAlgebraicFactor, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
      generalize √(firstEllipticRadicandValue a b c d (RealFunctions.csc (e + f * v))) = X
      generalize √(secondEllipticRadicandValue a b c d (RealFunctions.csc (e + f * v))) = Y
      generalize Heads.realEllipticE _ _ = Z
      have c1 := (sin_ne_zero_and_cos_ne_zero_of_cot hc).2
      field_simp
    · have ht := ok.self_of_nhds
      have c1 := hC.self_of_nhds
      have s0 := hS0.self_of_nhds
      have k0 := csc_ne_zero_of_sin_ne_zero s0
      have q0 := ht.Q
      have p0 := ht.P
      have r0 := Real.sqrt_pos.2 ht.rho
      have r1 := Real.sqrt_pos.2 p0
      have r2 := Real.sqrt_pos.2 q0
      have q1 := Real.sq_sqrt p0.le
      have q2 := Real.sq_sqrt q0.le
      have hAB : A = B := by hyp
      simp only [sineOfEllipticAmplitude, secondEllipticRadicandValue, pow_three_halves_real]
      generalize RealFunctions.csc (e + f * t) = s at *
      generalize Real.cot (e + f * t) = C at *
      subst hAB
      generalize √(a + b * s) = X at *
      generalize √(c + d * s) = Y at *
      rw [← q2]
      rw [← q1]
      have d1 : a * d + -(b * c) = -(b * c + -(a * d)) := by ring
      have d2 : d * a + -(c * b) = -(b * c + -(a * d)) := by ring
      generalize b * c + -(a * d) = D at *
      generalize √(_ * _) = Z at *
      field_simp

/-- An exact instance outside the former sign and discriminant region. -/
theorem rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart_instance :
    let R := rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart
    let E : HeadInterpretation ℝ := .none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then (-4) else if s = "b" then (-3) else
      if s = "c" then (-3) else if s = "d" then (-4) else if s = "f" ∨ s = "A" ∨ s = "B" then 1 else 0
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∃ t, ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v)
        (undefinedOnBranchCutsOf R.body R.offCutReal) := by
  dsimp only
  have hc : ∀ c ∈ rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation .none) (PowerExtension.realWithHeads .none)
        (fun s => if s = "a" then (-4) else if s = "b" then (-3) else if s = "c" then (-3) else
          if s = "d" then (-4) else if s = "f" ∨ s = "A" ∨ s = "B" then 1 else 0) c := by
    norm_num [rubi04_05_02_02Rule046FourTrigPowersClosedFormOnWrittenRatioChart, exteriorRatioConditions, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  exact ⟨hc, exteriorRatio046_witness .none _ hc⟩

end OSR.Rubi
