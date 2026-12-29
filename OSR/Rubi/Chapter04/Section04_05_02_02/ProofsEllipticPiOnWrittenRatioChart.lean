module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules024To033
public import OSR.Toolkit.EllipticRatioExteriorChart
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.EllipticRoot

@[expose] public noncomputable section

/-! The real elliptic Π primitive on its exact written cosecant ratio chart. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The written real elliptic Π result on the nonempty exterior ratio chart. -/
def rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart : CalculusRule := { rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm with
  id := "integration.rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:33"
  offCutReal := cosecantPiRatioCuts (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "c") (.var "d") (.var "a") (.var "b")
  conditions := [.ne (.var "f") (.int 0), .ne (.var "d") (.int 0),
    .gt (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.app2 .add (.var "c") (.var "d"))) (.int 0),
    .gt (.app2 .mul (.app2 .add (.var "c") (.var "d")) (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d")))) (.int 0),
    .ne (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "b"))) (.app2 .add (.var "c") (.var "d"))) (.int 0),
    .or (.gt (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "b"))) (.app2 .add (.var "c") (.var "d"))) (.int 0)) (.or (.gt (.app2 .add (.var "c") (.var "d")) (.int 0)) (.gt (.var "d") (.int 0))),
    .or (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "b"))) (.app2 .add (.var "c") (.var "d")))) (.or (.gt (.int 0) (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d")))) (.or (.gt (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 0)) (.gt (.int 0) (.var "b")))),
    .or (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "a")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "b"))) (.app2 .add (.var "c") (.var "d")))) (.or (.gt (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int 0)) (.gt (.int 0) (.var "d")))] }

def rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart.heads : List HeadSemantics := [Heads.ellipticPi]

private theorem elliptic_pi_weighted_ratio_chart_witness (E : HeadInterpretation ℝ) (env : String → ℝ)
    (hc : ∀ c ∈ rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) :
    ∃ t, ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v)
      (undefinedOnBranchCutsOf rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart.body rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart.offCutReal) := by
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart,ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at hc
  obtain ⟨hf,_,hchart⟩ := hc
  have hparam : ExteriorRatioChart (env "c") (env "d") (env "a") (env "b") := by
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
  · simp [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart,rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
      hs,hc,hU.le,hV.le,hVroot0,hUroot0, K.pow_neg_one, K.pow_two]
  · intro z hz
    change z ∈ cosecantPiRatioCuts _ _ _ _ _ at hz
    simp only [cosecantPiRatioCuts,
      List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
        rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart,rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, intValue?_neg_one_real, K.pow_neg_one, K.pow_two, hs,hc,hU,hV,hV0,h1,h2,hP0,hM0,neg_mul]
    · have h2' := neg_pos.mpr h2
      rw [← neg_mul, ← neg_mul, neg_add_rev, neg_neg] at h2'
      exact h2'
    · exact sq_pos_of_ne_zero hc

set_option maxHeartbeats 1700000 in
theorem rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart_holds_real :
    rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart.heads .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  refine ⟨ellipticPi_allHeadsHaveMeaning_real, fun E hE => ⟨?_,?_⟩⟩
  · intro env hc _
    exact elliptic_pi_weighted_ratio_chart_witness E env hc
  · intro env hcs t hF
    have K := PowerDerivativeLaws.realWithHeads E
    have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
      fun n φ m => (ReadsPi.real hE n φ m).1
    have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
      Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
    have h := hF.mono fun _ hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv
    have hF := h.mono fun _ hv => hv.1
    have hchart := h.mono fun _ hv => hv.2
    simp [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart, rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedForm, cosecantPiRatioCuts, CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf,
      ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvPi, hdPi,
      K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real,
      intValue?_neg_one_real] at hcs hF hchart ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    obtain ⟨f0,d0,hchart'⟩ := hcs
    have hn : b*c + -(a*d) ≠ 0 := by
      intro he
      exact hchart'.2.2.1.1 (by linarith)
    have hρ : 0 < (a+b)*(c+d)⁻¹ := by
      rcases mul_pos_iff.1 hchart'.1 with h | h
      · exact mul_pos h.1 (inv_pos.2 h.2)
      · exact mul_pos_of_neg_of_neg h.1 (inv_lt_zero.2 h.2)
    have ok : ∀ᶠ v in 𝓝 t, RatioIsAdmissible c d a b (RealFunctions.csc (e + f * v)) := by
      filter_upwards [hchart.1.2,hchart.2.1.2,hchart.2.2.1.2,hchart.2.2.2.1.2] with v hP hQ h1 h2
      exact ⟨hρ,hP,hQ,h1,by rw [← neg_mul, ← neg_mul, neg_add_rev, neg_neg]; exact h2⟩
    have hS0 : ∀ᶠ v in 𝓝 t, Real.sin (e+f*v) ≠ 0 := hchart.1.1
    have hcos : ∀ᶠ v in 𝓝 t, Real.cos (e+f*v) ≠ 0 := hchart.2.2.2.2.mono fun v hv => fun hz => by simp [hz] at hv
    have hC : ∀ᶠ v in 𝓝 t, Real.cot (e+f*v) ≠ 0 := by
      filter_upwards [hS0,hcos] with v hs hc using cot_ne hs hc
    have hk := hS0.mono fun v hv => (show HasDerivAt (fun x => RealFunctions.csc (e+f*x))
      (-(RealFunctions.csc (e+f*v)*Real.cot (e+f*v)*f)) v from hasDerivAt_csc_of_linear hv)
    have e1 : ∀ (s : ℝ), (a * d + -(b * c)) * (1 + -s) * ((a + b * s)⁻¹ * (c + d)⁻¹) = firstEllipticRadicandValue c d a b
        s := fun s => by
      unfold firstEllipticRadicandValue; ring
    have e2 : ∀ (s : ℝ), (b * c + -(a * d)) * (1 + s) * ((a + b * s)⁻¹ * (c + -d)⁻¹) = secondEllipticRadicandValue c d a b
        s := fun s => by
      unfold secondEllipticRadicandValue; ring
    have e3 : ∀ (s : ℝ), √((a + b) * (c + d)⁻¹) * √(c + d * s) * (√(a + b * s))⁻¹ = sineOfEllipticAmplitude c d a b s
        := fun s => by
      rfl
    have e4 : (a + -b) * (c + d) * ((c + -d)⁻¹ * (a + b)⁻¹) = ellipticParameterOfRatio c d a b := by
      unfold ellipticParameterOfRatio
      simp only [mul_inv]; ring
    have eN : ∀ᶠ v in 𝓝 t, 1 - b * (c + d) * ((a + b)⁻¹ * d⁻¹) * sineOfEllipticAmplitude c d a b (RealFunctions.csc (e + f * v)) ^
        2 = (a * d + -(b * c)) / (d * (a + b * RealFunctions.csc (e + f * v))) ∧ (a * d + -(b * c)) / (d * (a + b
        * RealFunctions.csc (e + f * v))) ≠ 0 := by
      filter_upwards [ok, hS0] with v hv hs
      have k0 := csc_ne_zero_of_sin_ne_zero hs
      have q0 := hv.Q
      have s0 := hv.add_ne_zero_of_numerator
      have s1 := hv.cd
      rw [hv.sineOfEllipticAmplitude_sq]
      generalize RealFunctions.csc (e + f * v) = s at *
      refine ⟨?_, ?_⟩
      · field_simp
        ring
      · have := hn; have h9 : a * d + -(b * c) ≠ 0 := fun h => hn (by linarith)
        refine div_ne_zero ?_ ?_ <;> positivity
    have h' : ∀ᶠ v in 𝓝 t, 0 < c + d * RealFunctions.csc (e + f * v) ∧
        0 < a + b * RealFunctions.csc (e + f * v) ∧
        Real.cot (e + f * v) ≠ 0 ∧
        0 < (a * d + -(b * c)) * (1 + -RealFunctions.csc (e + f * v)) * ((a + b * RealFunctions.csc (e + f * v))⁻¹ * (c +
            d)⁻¹) ∧
        0 < (b * c + -(a * d)) * (1 + RealFunctions.csc (e + f * v)) * ((a + b * RealFunctions.csc (e + f * v))⁻¹ * (c +
            -d)⁻¹) ∧
        -1 ≤ √((a + b) * (c + d)⁻¹) * √(c + d * RealFunctions.csc (e + f * v)) * (√(a + b * RealFunctions.csc (e + f *
            v)))⁻¹ ∧
        √((a + b) * (c + d)⁻¹) * √(c + d * RealFunctions.csc (e + f * v)) * (√(a + b * RealFunctions.csc (e + f * v)))⁻¹ ≤ 1
            ∧
        Heads.RealEllipticPiDomain (b * (c + d) * ((a + b)⁻¹ * d⁻¹)) (Real.arcsin (√((a + b) * (c +
            d)⁻¹) * √(c + d * RealFunctions.csc (e + f * v)) * (√(a + b * RealFunctions.csc (e + f * v)))⁻¹)) ((a + -b) * (c
            + d) * ((c + -d)⁻¹ * (a + b)⁻¹)) ∧
        Real.sin (e + f * v) ≠ 0 := by
      filter_upwards [ok, hC, hS0, eN] with v hv hc hs hn2
      exact ⟨hv.P,
        hv.Q,
        hc,
        by rw [e1 _]; exact hv.r1,
        by rw [e2 _]; exact hv.r2,
        by rw [e3 _]; exact hv.sineOfEllipticAmplitude_mem_Icc.1,
        by rw [e3 _]; exact hv.sineOfEllipticAmplitude_mem_Icc.2,
        by rw [e3 _, e4]; exact hv.realEllipticPiDomain_of_ne (hn2.1 ▸ hn2.2),
        hs⟩
    have u1 := ok.self_of_nhds.add_ne_zero_of_numerator
    have u2 := ok.self_of_nhds.sub_ne_zero_of_numerator
    have u3 := ok.self_of_nhds.cd
    have u4 := ok.self_of_nhds.rho
    refine ⟨by ell_dom h', ?_⟩
    have main := (hasDerivAt_ellipticPi_of_ratio (C := fun v => Real.cot (e + f * v)) (ε := (-1)) hk.self_of_nhds
      (continuousAt_cot_linear hS0.self_of_nhds) hC.self_of_nhds (fun v h => cot_sq_eq_neg_one_sub_csc_sq h) (by norm_num) ok (n := b * (c
          + d) * ((a + b)⁻¹ * d⁻¹)) eN.self_of_nhds.1 eN.self_of_nhds.2).const_mul
        (-(2 * (√((a + b) * (c + d)⁻¹))⁻¹ * (f⁻¹ * d⁻¹)))
    refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [ok, hC, hS0] with v hv hc hs
      have q0 := hv.Q
      rw [e1 _, e2 _, e3 _, e4]
      simp only [ellipticRatioAlgebraicFactor, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
      generalize √(firstEllipticRadicandValue c d a b (RealFunctions.csc (e + f * v))) = X
      generalize √(secondEllipticRadicandValue c d a b (RealFunctions.csc (e + f * v))) = Y
      generalize Heads.realEllipticPi _ _ _ = Z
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
      simp only [sineOfEllipticAmplitude]
      generalize RealFunctions.csc (e + f * t) = s at *
      generalize Real.cot (e + f * t) = C at *
      generalize √(c + d * s) = X at *
      generalize √(a + b * s) = Y at *
      rw [← q2]
      rw [← q1]
      have d1 : a * d + -(b * c) = -(b * c + -(a * d)) := by ring
      have d2 : d * a + -(c * b) = -(b * c + -(a * d)) := by ring
      rw [d1]
      rw [d2]
      generalize b * c + -(a * d) = D at *
      generalize √(_ * _) = Z at *
      field_simp

/-- An exact instance on the negative exterior ray, outside the old parameter selectors. -/
theorem rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart_instance :
    let R := rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart
    let E : HeadInterpretation ℝ := .none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" ∨ s = "c" then -4 else
      if s = "b" then -3 else if s = "d" then -2 else if s = "f" then 1 else 0
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∃ t, ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v)
        (undefinedOnBranchCutsOf R.body R.offCutReal) := by
  dsimp only
  have hc : ∀ c ∈ rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation .none) (PowerExtension.realWithHeads .none)
        (fun s => if s = "a" ∨ s = "c" then -4 else
          if s = "b" then -3 else if s = "d" then -2 else if s = "f" then 1 else 0) c := by
    norm_num [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormOnWrittenPiChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  exact ⟨hc, elliptic_pi_weighted_ratio_chart_witness .none _ hc⟩

end OSR.Rubi
