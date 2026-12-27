module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules019To046
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules024To033
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticRatio
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals over ℝ whose amplitude is the inverse sine of the square root of a
quotient, away from the points where the result divides by zero (`OSR/Toolkit/EllipticRatio.lean`).
-/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI 4.5.2.2 #33 for `c > |d| and b > |a|`, away from `cos(e + f x) = 0`, over ℝ. -/
theorem rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormNondegenerate.heads rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormNondegenerate .real := by
  refine ⟨ellipticPi_allHeadsHaveMeaning_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs he
    subst he
    simp only [DefinedWithPowers, evalWithPowers, true_and]
    exact eventually_cos_linear_ne_zero _ (by tauto) t
  have K := PowerDerivativeLaws.realWithHeads E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rubi04_05_02_02Rule033CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscClosedFormNondegenerate, undefinedAtZerosOf, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvPi, hdPi,
    K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by hyp
  have b0 : b ≠ 0 := by hyp
  have c0 : c ≠ 0 := by hyp
  have d0 : d ≠ 0 := by hyp
  have f0 : f ≠ 0 := by hyp
  have hn : b * c + -(a * d) ≠ 0 := by hyp
  have hC0 : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := by hyp
  have hS0 : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.cot (e + f * v) ≠ 0 := by
    filter_upwards [hS0, hC0] with v h1 h2 using cot_ne h1 h2
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => RealFunctions.csc (e + f * v)) (-(RealFunctions.csc (e + f * v) * Real.cot
      (e + f * v) * f)) v ∧
      -(RealFunctions.csc (e + f * v) * Real.cot (e + f * v) * f) ≠ 0 := by
    filter_upwards [hS0, hC] with v h1 h2
    exact ⟨hasDerivAt_csc_of_linear h1, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (csc_ne_zero_of_sin_ne_zero h1) h2) f0)⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ c + d * RealFunctions.csc (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < c + d * RealFunctions.csc (e + f * v) := eventually_linear_pos_of_eventually_nonneg d0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * RealFunctions.csc (e + f * v) := by hyp
  have hQ : ∀ᶠ v in 𝓝 t, 0 < a + b * RealFunctions.csc (e + f * v) := eventually_linear_pos_of_eventually_nonneg b0 hk hQ'
  have ok : ∀ᶠ v in 𝓝 t, RatioIsAdmissible c d a b (RealFunctions.csc (e + f * v)) := by
    filter_upwards [hP, hQ, hC] with v h1 h2 h3
    exact .of_one_lt_sq h1 h2 (one_lt_csc_sq_of_cot_ne_zero h3) (by hyp) (by hyp) (by hyp) (by hyp)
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
      by rw [e3 _, e4]; exact ⟨hv.dom, by rw [hv.sin_arcsin_sineOfEllipticAmplitude_sq, hn2.1]; exact hn2.2, fun _ => hv.abs_lt⟩,
      hs⟩
  have u1 := ok.self_of_nhds.add_ne_zero_of_numerator
  have u2 := ok.self_of_nhds.sub_ne_zero_of_numerator
  have u3 := ok.self_of_nhds.cd
  have u4 := ok.self_of_nhds.rho
  refine ⟨by ell_dom h', ?_⟩
  have main := (hasDerivAt_ellipticPi_of_ratio (C := fun v => Real.cot (e + f * v)) (ε := (-1)) hk.self_of_nhds.1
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

set_option maxHeartbeats 1000000 in
/-- RUBI 4.5.2.2 #35 for `a > |b| and d > |c|`, away from `cos(e + f x) = 0`, over ℝ. -/
theorem rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormNondegenerate.heads rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormNondegenerate .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs he
    subst he
    simp only [DefinedWithPowers, evalWithPowers, true_and]
    exact eventually_cos_linear_ne_zero _ (by tauto) t
  have K := PowerDerivativeLaws.realWithHeads E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE).dom
  simp [rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedFormNondegenerate, undefinedAtZerosOf, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvF, hdF,
    K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by hyp
  have b0 : b ≠ 0 := by hyp
  have c0 : c ≠ 0 := by hyp
  have d0 : d ≠ 0 := by hyp
  have f0 : f ≠ 0 := by hyp
  have hn : b * c + -(a * d) ≠ 0 := by hyp
  have hC0 : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := by hyp
  have hS0 : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.cot (e + f * v) ≠ 0 := by
    filter_upwards [hS0, hC0] with v h1 h2 using cot_ne h1 h2
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => RealFunctions.csc (e + f * v)) (-(RealFunctions.csc (e + f * v) * Real.cot
      (e + f * v) * f)) v ∧
      -(RealFunctions.csc (e + f * v) * Real.cot (e + f * v) * f) ≠ 0 := by
    filter_upwards [hS0, hC] with v h1 h2
    exact ⟨hasDerivAt_csc_of_linear h1, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (csc_ne_zero_of_sin_ne_zero h1) h2) f0)⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * RealFunctions.csc (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < a + b * RealFunctions.csc (e + f * v) := eventually_linear_pos_of_eventually_nonneg b0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ c + d * RealFunctions.csc (e + f * v) := by hyp
  have hQ : ∀ᶠ v in 𝓝 t, 0 < c + d * RealFunctions.csc (e + f * v) := eventually_linear_pos_of_eventually_nonneg d0 hk hQ'
  have ok : ∀ᶠ v in 𝓝 t, RatioIsAdmissible a b c d (RealFunctions.csc (e + f * v)) := by
    filter_upwards [hP, hQ, hC] with v h1 h2 h3
    exact .of_one_lt_sq h1 h2 (one_lt_csc_sq_of_cot_ne_zero h3) (by hyp) (by hyp) (by hyp) (by hyp)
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
      Heads.RealEllipticDomain (Real.arcsin (√((c + d) * (a + b)⁻¹) * √(a + b * RealFunctions.csc (e + f * v))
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
      by rw [e3 _, e4]; exact hv.dom,
      hs⟩
  have u1 := ok.self_of_nhds.add_ne_zero_of_numerator
  have u2 := ok.self_of_nhds.sub_ne_zero_of_numerator
  have u3 := ok.self_of_nhds.cd
  have u4 := ok.self_of_nhds.rho
  refine ⟨by ell_dom h', ?_⟩
  have main := (hasDerivAt_ellipticF_of_ratio (C := fun v => Real.cot (e + f * v)) (ε := (-1)) hk.self_of_nhds.1
    (continuousAt_cot_linear hS0.self_of_nhds) hC.self_of_nhds (fun v h => cot_sq_eq_neg_one_sub_csc_sq h) (by norm_num) ok).const_mul
      (-(2 * (√((c + d) * (a + b)⁻¹))⁻¹ * ((b * c + -(a * d))⁻¹ * f⁻¹)))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [ok, hC, hS0] with v hv hc hs
    have q0 := hv.Q
    rw [e1 _, e2 _, e3 _, e4]
    simp only [ellipticRatioAlgebraicFactor, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]
    generalize √(firstEllipticRadicandValue a b c d (RealFunctions.csc (e + f * v))) = X
    generalize √(secondEllipticRadicandValue a b c d (RealFunctions.csc (e + f * v))) = Y
    generalize Heads.realEllipticF _ _ = Z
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
    generalize √(a + b * s) = X at *
    generalize √(c + d * s) = Y at *
    rw [← q1]
    have d1 : a * d + -(b * c) = -(b * c + -(a * d)) := by ring
    have d2 : d * a + -(c * b) = -(b * c + -(a * d)) := by ring
    generalize b * c + -(a * d) = D at *
    generalize √(_ * _) = Z at *
    field_simp

set_option maxHeartbeats 1000000 in
/-- RUBI 4.5.2.2 #46 for `a > |b| and d > |c|`, away from `cos(e + f x) = 0`, over ℝ. -/
theorem rubi04_05_02_02Rule046FourTrigPowersClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule046FourTrigPowersClosedFormNondegenerate.heads rubi04_05_02_02Rule046FourTrigPowersClosedFormNondegenerate .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rubi04_05_02_02Rule046FourTrigPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs he
    subst he
    simp only [DefinedWithPowers, evalWithPowers, true_and]
    exact eventually_cos_linear_ne_zero _ (by tauto) t
  have K := PowerDerivativeLaws.realWithHeads E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (EllipticEHeadHasItsMeaning.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp [rubi04_05_02_02Rule046FourTrigPowersClosedFormNondegenerate, undefinedAtZerosOf, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE,
    K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f at *
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by hyp
  have b0 : b ≠ 0 := by hyp
  have c0 : c ≠ 0 := by hyp
  have d0 : d ≠ 0 := by hyp
  have f0 : f ≠ 0 := by hyp
  have hn : b * c + -(a * d) ≠ 0 := by hyp
  have hC0 : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := by hyp
  have hS0 : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.cot (e + f * v) ≠ 0 := by
    filter_upwards [hS0, hC0] with v h1 h2 using cot_ne h1 h2
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => RealFunctions.csc (e + f * v)) (-(RealFunctions.csc (e + f * v) * Real.cot
      (e + f * v) * f)) v ∧
      -(RealFunctions.csc (e + f * v) * Real.cot (e + f * v) * f) ≠ 0 := by
    filter_upwards [hS0, hC] with v h1 h2
    exact ⟨hasDerivAt_csc_of_linear h1, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (csc_ne_zero_of_sin_ne_zero h1) h2) f0)⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * RealFunctions.csc (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < a + b * RealFunctions.csc (e + f * v) := eventually_linear_pos_of_eventually_nonneg b0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ c + d * RealFunctions.csc (e + f * v) := by
    have : ∀ᶠ v in 𝓝 t, (∃ n, intValue? (3 * 2⁻¹ : ℝ) = some n ∧ (n < 0 → ¬c + d * RealFunctions.csc (e + f *
        v) = 0)) ∨
        (PowerExtension.realWithHeads E).powDefined (c + d * RealFunctions.csc (e + f * v)) (3 * 2⁻¹) := by hyp
    exact this.mono fun v hv => nonneg_of_pow_three_halves_defined hv
  have hQ : ∀ᶠ v in 𝓝 t, 0 < c + d * RealFunctions.csc (e + f * v) := eventually_linear_pos_of_eventually_nonneg d0 hk hQ'
  have ok : ∀ᶠ v in 𝓝 t, RatioIsAdmissible a b c d (RealFunctions.csc (e + f * v)) := by
    filter_upwards [hP, hQ, hC] with v h1 h2 h3
    exact .of_one_lt_sq h1 h2 (one_lt_csc_sq_of_cot_ne_zero h3) (by hyp) (by hyp) (by hyp) (by hyp)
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
  have main := (hasDerivAt_ellipticE_of_ratio (C := fun v => Real.cot (e + f * v)) (ε := (-1)) hk.self_of_nhds.1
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

set_option maxHeartbeats 1000000 in
/-- RUBI 4.5.2.2 #45 for `a > |b| and d > |c|`, away from `sin(e + f x) = 0`, over ℝ. -/
theorem rubi04_05_02_02Rule045FourTrigPowersClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule045FourTrigPowersClosedFormNondegenerate.heads rubi04_05_02_02Rule045FourTrigPowersClosedFormNondegenerate .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rubi04_05_02_02Rule045FourTrigPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs he
    subst he
    simp only [DefinedWithPowers, evalWithPowers, true_and]
    exact eventually_sin_linear_ne_zero _ (by tauto) t
  have K := PowerDerivativeLaws.realWithHeads E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (EllipticEHeadHasItsMeaning.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp [rubi04_05_02_02Rule045FourTrigPowersClosedFormNondegenerate, undefinedAtZerosOf, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE,
    K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f at *
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by hyp
  have b0 : b ≠ 0 := by hyp
  have c0 : c ≠ 0 := by hyp
  have d0 : d ≠ 0 := by hyp
  have f0 : f ≠ 0 := by hyp
  have hn : b * c + -(a * d) ≠ 0 := by hyp
  have hC0 : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0 := by hyp
  have hS0 : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.tan (e + f * v) ≠ 0 := by
    filter_upwards [hS0, hC0] with v h1 h2 using tan_ne h2 h1
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => RealFunctions.sec (e + f * v)) (RealFunctions.sec (e + f * v) * Real.tan (e
      + f * v) * f) v ∧
      RealFunctions.sec (e + f * v) * Real.tan (e + f * v) * f ≠ 0 := by
    filter_upwards [hS0, hC] with v h1 h2
    exact ⟨hasDerivAt_sec_of_linear h1, mul_ne_zero (mul_ne_zero (sec_ne h1) h2) f0⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * RealFunctions.sec (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < a + b * RealFunctions.sec (e + f * v) := eventually_linear_pos_of_eventually_nonneg b0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ c + d * RealFunctions.sec (e + f * v) := by
    have : ∀ᶠ v in 𝓝 t, (∃ n, intValue? (3 * 2⁻¹ : ℝ) = some n ∧ (n < 0 → ¬c + d * RealFunctions.sec (e + f *
        v) = 0)) ∨
        (PowerExtension.realWithHeads E).powDefined (c + d * RealFunctions.sec (e + f * v)) (3 * 2⁻¹) := by hyp
    exact this.mono fun v hv => nonneg_of_pow_three_halves_defined hv
  have hQ : ∀ᶠ v in 𝓝 t, 0 < c + d * RealFunctions.sec (e + f * v) := eventually_linear_pos_of_eventually_nonneg d0 hk hQ'
  have ok : ∀ᶠ v in 𝓝 t, RatioIsAdmissible a b c d (RealFunctions.sec (e + f * v)) := by
    filter_upwards [hP, hQ, hC] with v h1 h2 h3
    exact .of_one_lt_sq h1 h2 (one_lt_sec_sq_of_tan_ne_zero h3) (by hyp) (by hyp) (by hyp) (by hyp)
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
  have main := (hasDerivAt_ellipticE_of_ratio (C := fun v => Real.tan (e + f * v)) (ε := (-1)) hk.self_of_nhds.1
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

end

end OSR.Rubi
