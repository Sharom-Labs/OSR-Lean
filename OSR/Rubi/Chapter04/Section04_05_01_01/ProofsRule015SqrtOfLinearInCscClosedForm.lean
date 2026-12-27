module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules015To019
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticRatio
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.1: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals over ℝ whose amplitude is the inverse sine of the square root of a
quotient, away from the points where the result divides by zero (`OSR/Toolkit/EllipticRatio.lean`).
-/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI 4.5.1.1 #14 for `b > |a|`, away from `cos(c + d x) = 0`, over ℝ. -/
theorem rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormNondegenerate.heads rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormNondegenerate .real := by
  refine ⟨ellipticPi_allHeadsHaveMeaning_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs he
    subst he
    simp only [DefinedWithPowers, evalWithPowers, true_and]
    exact eventually_cos_linear_ne_zero _ (by tauto) t
  have K := PowerDerivativeLaws.realWithHeads E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rubi04_05_01_01Rule015SqrtOfLinearInCscClosedFormNondegenerate, undefinedAtZerosOf, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvPi, hdPi,
    K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by hyp
  have b0 : b ≠ 0 := by hyp
  have d0 : d ≠ 0 := by hyp
  have hC0 : ∀ᶠ v in 𝓝 t, Real.cos (c + d * v) ≠ 0 := by hyp
  have hS0 : ∀ᶠ v in 𝓝 t, Real.sin (c + d * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.cot (c + d * v) ≠ 0 := by
    filter_upwards [hS0, hC0] with v h1 h2 using cot_ne h1 h2
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => RealFunctions.csc (c + d * v)) (-(RealFunctions.csc (c + d * v) * Real.cot
      (c + d * v) * d)) v ∧
      -(RealFunctions.csc (c + d * v) * Real.cot (c + d * v) * d) ≠ 0 := by
    filter_upwards [hS0, hC] with v h1 h2
    exact ⟨hasDerivAt_csc_of_linear h1, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (csc_ne_zero_of_sin_ne_zero h1) h2) d0)⟩
  have hQ : ∀ᶠ v in 𝓝 t, 0 < a + b * RealFunctions.csc (c + d * v) := eventually_linear_pos_of_eventually_nonneg b0 hk (by hyp)
  have hP : ∀ᶠ v in 𝓝 t, 0 < 1 + 0 * RealFunctions.csc (c + d * v) := .of_forall fun v => by norm_num
  have ok : ∀ᶠ v in 𝓝 t, RatioIsAdmissible 1 0 a b (RealFunctions.csc (c + d * v)) := by
    filter_upwards [hP, hQ, hC] with v h1 h2 h3
    exact .of_one_lt_sq h1 h2 (one_lt_csc_sq_of_cot_ne_zero h3) one_pos (by norm_num) (by hyp) (by hyp)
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
      by rw [e3 _, e4]; exact ⟨hv.dom, by rw [hv.sin_arcsin_sineOfEllipticAmplitude_sq, hn2.1]; exact hn2.2, fun _ => hv.abs_lt⟩,
      hs⟩
  have u1 := ok.self_of_nhds.add_ne_zero_of_numerator
  have u2 := ok.self_of_nhds.sub_ne_zero_of_numerator
  have u3 := ok.self_of_nhds.cd
  have u4 := ok.self_of_nhds.rho
  have u5 : 0 < a + b := by simpa using u4
  refine ⟨by ell_dom h', ?_⟩
  have main := (hasDerivAt_ellipticPi_of_ratio (C := fun v => Real.cot (c + d * v)) (ε := (-1)) hk.self_of_nhds.1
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

end

end OSR.Rubi
