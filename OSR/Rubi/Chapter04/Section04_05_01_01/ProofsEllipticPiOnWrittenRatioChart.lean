module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules015To019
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

/-- The written real elliptic Π result on either exterior ray. -/
def rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart : CalculusRule := { rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm with
  id := "integration.rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:14"
  offCutReal := (cosecantPiRatioCuts (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 1) (.int 0) (.var "a") (.var "b")).tail
  conditions := [.ne (.var "d") (.int 0), .ne (.var "b") (.int 0), .gt (.app2 .add (.var "a") (.var "b")) (.int 0)] }

def rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart.heads : List HeadSemantics := [Heads.ellipticPi]

private theorem single_base_elliptic_pi_chart_witness (E : HeadInterpretation ℝ) (env : String → ℝ)
    (hc : ∀ c ∈ rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) :
    ∃ t, ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v)
      (undefinedOnBranchCutsOf rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart.body rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart.offCutReal) := by
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart,ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at hc
  obtain ⟨hd,hb,hab⟩ := hc
  have hparam : ExteriorRatioChart 1 0 (env "a") (env "b") := by
    unfold ExteriorRatioChart
    simp only [add_zero, sub_zero, mul_one, zero_mul, one_mul, zero_sub]
    refine ⟨hab, zero_lt_one, ?_⟩
    rcases lt_or_gt_of_ne hb with h | h
    · exact .inr ⟨neg_pos.2 h, .inl ⟨zero_lt_one, .inr h⟩⟩
    · exact .inl ⟨neg_lt_zero.2 h, .inl zero_lt_one⟩
  obtain ⟨t,ht⟩ := exteriorRatioChart_near_trig (e := env "c") hparam hd false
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
  · simp [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart,rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
      hs,hc,hU.le,hV.le,hVroot0,hUroot0, K.pow_neg_one, K.pow_two]
  · intro z hz
    change z ∈ (cosecantPiRatioCuts _ (.int 1) (.int 0) _ _).tail at hz
    simp only [cosecantPiRatioCuts,
      List.tail_cons,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    all_goals
      simp [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
        rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart,rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, intValue?_neg_one_real, K.pow_neg_one, K.pow_two, hs,hc,hU,hV,hV0,h1,h2,hP0,hM0,neg_mul]
    exact sq_pos_of_ne_zero hc

set_option maxHeartbeats 1700000 in
theorem rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart_holds_real :
    rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart.HoldsForAllExponentsWithHeads rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart.heads .real := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts_real
  refine ⟨ellipticPi_allHeadsHaveMeaning_real, fun E hE => ⟨?_,?_⟩⟩
  · intro env hc _
    exact single_base_elliptic_pi_chart_witness E env hc
  · intro env hcs t hF
    have K := PowerDerivativeLaws.realWithHeads E
    have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
      fun n φ m => (ReadsPi.real hE n φ m).1
    have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
      Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
    have h := hF.mono fun _ hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv
    have hF := h.mono fun _ hv => hv.1
    have hchart := h.mono fun _ hv => hv.2
    simp [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart, rubi04_05_01_01Rule015SqrtOfLinearInCscClosedForm, cosecantPiRatioCuts, CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf,
      ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvPi, hdPi,
      K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real,
      intValue?_neg_one_real] at hcs hF hchart ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
    obtain ⟨d0,b0,hρ⟩ := hcs
    have ok : ∀ᶠ v in 𝓝 t, RatioIsAdmissible 1 0 a b (RealFunctions.csc (c + d * v)) := by
      filter_upwards [hchart.1.2,hchart.2.1.2,hchart.2.2.1.2] with v hQ h1 h2
      refine ⟨by simpa using hρ, by norm_num, hQ, ?_, ?_⟩
      · simpa [neg_mul] using h1
      · simpa using h2
    have hS0 : ∀ᶠ v in 𝓝 t, Real.sin (c+d*v) ≠ 0 := hchart.1.1
    have hcos : ∀ᶠ v in 𝓝 t, Real.cos (c+d*v) ≠ 0 := hchart.2.2.2.mono fun v hv => fun hz => by simp [hz] at hv
    have hC : ∀ᶠ v in 𝓝 t, Real.cot (c+d*v) ≠ 0 := by
      filter_upwards [hS0,hcos] with v hs hc using cot_ne hs hc
    have hk := hS0.mono fun v hv => (show HasDerivAt (fun x => RealFunctions.csc (c+d*x))
      (-(RealFunctions.csc (c+d*v)*Real.cot (c+d*v)*d)) v from hasDerivAt_csc_of_linear hv)
    have e1 : ∀ (s : ℝ), -(b * (1 + -s) * (a + b * s)⁻¹) = firstEllipticRadicandValue 1 0 a b s := fun s => by
      unfold firstEllipticRadicandValue; simp only [add_zero, inv_one]; ring
    have e2 : ∀ (s : ℝ), b * (1 + s) * (a + b * s)⁻¹ = secondEllipticRadicandValue 1 0 a b s := fun s => by
      unfold secondEllipticRadicandValue; simp only [neg_zero, add_zero, inv_one]; ring
    have e3 : ∀ (s : ℝ), √(a + b) * (√(a + b * s))⁻¹ = sineOfEllipticAmplitude 1 0 a b s := fun s => by
      simp [sineOfEllipticAmplitude]
    have e4 : (a + -b) * (a + b)⁻¹ = ellipticParameterOfRatio 1 0 a b := by
      unfold ellipticParameterOfRatio
      simp only [neg_zero, add_zero, one_mul]
    have eN : ∀ᶠ v in 𝓝 t, 1 - a * (a + b)⁻¹ * sineOfEllipticAmplitude 1 0 a b (RealFunctions.csc (c + d * v)) ^ 2 = b * RealFunctions.csc (c
        + d * v) / (a + b * RealFunctions.csc (c + d * v)) ∧ b * RealFunctions.csc (c + d * v) / (a + b * RealFunctions.csc (c + d *
        v)) ≠ 0 := by
      filter_upwards [ok, hS0] with v hv hs
      have k0 := csc_ne_zero_of_sin_ne_zero hs
      have q0 := hv.Q
      have s0 := hv.add_ne_zero_of_numerator
      have s1 := hv.cd
      rw [hv.sineOfEllipticAmplitude_sq]
      generalize RealFunctions.csc (c + d * v) = s at *
      refine ⟨?_, ?_⟩
      · simp only [add_zero, zero_mul, mul_one, one_mul]
        field_simp
        ring
      · refine div_ne_zero ?_ ?_ <;> positivity
    have h' : ∀ᶠ v in 𝓝 t, 0 < 1 + 0 * RealFunctions.csc (c + d * v) ∧
        0 < a + b * RealFunctions.csc (c + d * v) ∧
        Real.cot (c + d * v) ≠ 0 ∧
        b * (1 + -RealFunctions.csc (c + d * v)) * (a + b * RealFunctions.csc (c + d * v))⁻¹ < 0 ∧
        0 < b * (1 + RealFunctions.csc (c + d * v)) * (a + b * RealFunctions.csc (c + d * v))⁻¹ ∧
        -1 ≤ √(a + b) * (√(a + b * RealFunctions.csc (c + d * v)))⁻¹ ∧
        √(a + b) * (√(a + b * RealFunctions.csc (c + d * v)))⁻¹ ≤ 1 ∧
        Heads.RealEllipticPiDomain (a * (a + b)⁻¹) (Real.arcsin (√(a + b) * (√(a + b * RealFunctions.csc (c + d *
            v)))⁻¹)) ((a + -b) * (a + b)⁻¹) ∧
        Real.sin (c + d * v) ≠ 0 := by
      filter_upwards [ok, hC, hS0, eN] with v hv hc hs hn2
      exact ⟨hv.P,
        hv.Q,
        hc,
        by have h := hv.r1; rw [← firstEllipticRadicandValue, ← e1] at h; exact neg_pos.1 h,
        by rw [e2 _]; exact hv.r2,
        by rw [e3 _]; exact hv.sineOfEllipticAmplitude_mem_Icc.1,
        by rw [e3 _]; exact hv.sineOfEllipticAmplitude_mem_Icc.2,
        by rw [e3 _, e4]; exact hv.realEllipticPiDomain_of_ne (hn2.1 ▸ hn2.2),
        hs⟩
    have u1 := ok.self_of_nhds.add_ne_zero_of_numerator
    have u2 := ok.self_of_nhds.sub_ne_zero_of_numerator
    have u3 := ok.self_of_nhds.cd
    have u4 := ok.self_of_nhds.rho
    have u5 : 0 < a + b := by simpa using u4
    refine ⟨by ell_dom h', ?_⟩
    have main := (hasDerivAt_ellipticPi_of_ratio (C := fun v => Real.cot (c + d * v)) (ε := (-1)) hk.self_of_nhds
      (continuousAt_cot_linear hS0.self_of_nhds) hC.self_of_nhds (fun v h => cot_sq_eq_neg_one_sub_csc_sq h) (by norm_num) ok (n := a * (a
          + b)⁻¹) eN.self_of_nhds.1 eN.self_of_nhds.2).const_mul
        (2 * (√(a + b))⁻¹ * d⁻¹)
    refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [ok, hC, hS0] with v hv hc hs
      have q0 := hv.Q
      rw [e2 _, e3 _, e4]
      rw [e1 _]
      simp only [ellipticRatioAlgebraicFactor, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
      generalize √(firstEllipticRadicandValue 1 0 a b (RealFunctions.csc (c + d * v))) = X
      generalize √(secondEllipticRadicandValue 1 0 a b (RealFunctions.csc (c + d * v))) = Y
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
      simp only [zero_mul, add_zero, inv_one, mul_one, Real.sqrt_one] at *
      generalize RealFunctions.csc (c + d * t) = s at *
      generalize Real.cot (c + d * t) = C at *
      generalize √(1) = X at *
      generalize √(a + b * s) = Y at *
      rw [← q2]
      generalize √(_ * _) = Z at *
      field_simp
      ring

/-- An exact instance on the negative exterior ray, outside the old parameter selectors. -/
theorem rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart_instance :
    let R := rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart
    let E : HeadInterpretation ℝ := .none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then 2 else if s = "b" then -1 else if s = "d" then 1 else 0
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∃ t, ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v)
        (undefinedOnBranchCutsOf R.body R.offCutReal) := by
  dsimp only
  have hc : ∀ c ∈ rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation .none) (PowerExtension.realWithHeads .none)
        (fun s => if s = "a" then 2 else if s = "b" then -1 else if s = "d" then 1 else 0) c := by
    norm_num [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormOnWrittenPiChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  exact ⟨hc, single_base_elliptic_pi_chart_witness .none _ hc⟩

end OSR.Rubi
