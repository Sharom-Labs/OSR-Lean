module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules029To031
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticRatio
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals over ℝ whose amplitude is the inverse sine of the square root of a
quotient, away from the points where the result divides by zero (`OSR/Toolkit/EllipticRatio.lean`).
-/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI 4.1.3.1 #31 for `(b c - a d)/(c + d) < 0 < (b c - a d)/(c - d)`, away from `cos(e + f x) =
0`, over ℝ. -/
theorem rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormNondegenerate.heads rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormNondegenerate .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs he
    subst he
    simp only [DefinedWithPowers, evalWithPowers, true_and]
    exact eventually_cos_linear_ne_zero _ (by tauto) t
  have K := PowerDerivativeLaws.realWithHeads E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (EllipticEHeadHasItsMeaning.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp [rubi04_01_03_01Rule031ThreePowersOfLinearInSinClosedFormNondegenerate, undefinedAtZerosOf, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE,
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
  have hC : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := hC0
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => Real.sin (e + f * v)) (Real.cos (e + f * v) * f) v ∧
      Real.cos (e + f * v) * f ≠ 0 :=
    hC.mono fun v h => ⟨hasDerivAt_const_add_mul_id.sin, mul_ne_zero h f0⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ c + d * Real.sin (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < c + d * Real.sin (e + f * v) := eventually_linear_pos_of_eventually_nonneg d0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * Real.sin (e + f * v) := by
    have : ∀ᶠ v in 𝓝 t, (∃ n, intValue? (3 * 2⁻¹ : ℝ) = some n ∧ (n < 0 → ¬a + b * Real.sin (e + f *
        v) = 0)) ∨
        (PowerExtension.realWithHeads E).powDefined (a + b * Real.sin (e + f * v)) (3 * 2⁻¹) := by hyp
    exact this.mono fun v hv => nonneg_of_pow_three_halves_defined hv
  have hQ : ∀ᶠ v in 𝓝 t, 0 < a + b * Real.sin (e + f * v) := eventually_linear_pos_of_eventually_nonneg b0 hk hQ'
  have ok : ∀ᶠ v in 𝓝 t, RatioIsAdmissible c d a b (Real.sin (e + f * v)) := by
    filter_upwards [hP, hQ, hC] with v h1 h2 h3
    refine .of_sq_lt_one h1 h2 (sin_sq_lt_one_of_cos_ne_zero h3) ?_ ?_ ?_
    · assumption
    · have : (b * c + -(a * d)) * (c + d)⁻¹ < 0 := by hyp
      linarith
    · have : 0 < (b * c + -(a * d)) * (c + -d)⁻¹ := by hyp
      linarith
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
  have h' : ∀ᶠ v in 𝓝 t, 0 < c + d * Real.sin (e + f * v) ∧
      0 < a + b * Real.sin (e + f * v) ∧
      Real.cos (e + f * v) ≠ 0 ∧
      0 < (a * d + -(b * c)) * (1 + -Real.sin (e + f * v)) * ((a + b * Real.sin (e + f * v))⁻¹ * (c
          + d)⁻¹) ∧
      0 < (b * c + -(a * d)) * (1 + Real.sin (e + f * v)) * ((a + b * Real.sin (e + f * v))⁻¹ * (c +
          -d)⁻¹) ∧
      -1 ≤ √((a + b) * (c + d)⁻¹) * √(c + d * Real.sin (e + f * v)) * (√(a + b * Real.sin (e + f *
          v)))⁻¹ ∧
      √((a + b) * (c + d)⁻¹) * √(c + d * Real.sin (e + f * v)) * (√(a + b * Real.sin (e + f * v)))⁻¹
          ≤ 1 ∧
      Heads.RealEllipticEDomain (Real.arcsin (√((a + b) * (c + d)⁻¹) * √(c + d * Real.sin (e + f *
          v)) * (√(a + b * Real.sin (e + f * v)))⁻¹)) ((a + -b) * (c + d) * ((c + -d)⁻¹ * (a +
          b)⁻¹)) := by
    filter_upwards [ok, hC] with v hv hc
    exact ⟨hv.P,
      hv.Q,
      hc,
      by rw [e1 _]; exact hv.r1,
      by rw [e2 _]; exact hv.r2,
      by rw [e3 _]; exact hv.sineOfEllipticAmplitude_mem_Icc.1,
      by rw [e3 _]; exact hv.sineOfEllipticAmplitude_mem_Icc.2,
      by rw [e3 _, e4]; exact hv.realEllipticEDomain⟩
  have u1 := ok.self_of_nhds.add_ne_zero_of_numerator
  have u2 := ok.self_of_nhds.sub_ne_zero_of_numerator
  have u3 := ok.self_of_nhds.cd
  have u4 := ok.self_of_nhds.rho
  refine ⟨by ell_dom h', ?_⟩
  have main := (hasDerivAt_ellipticE_of_ratio (C := fun v => Real.cos (e + f * v)) (ε := 1) hk.self_of_nhds.1
    (by fun_prop) hC.self_of_nhds (fun v _ => by linear_combination Real.sin_sq_add_cos_sq (e + f *
        v)) (by norm_num) ok).const_mul
      (-(2 * A * (c + -d) * (√((a + b) * (c + d)⁻¹))⁻¹ * (((b * c + -(a * d)) ^ 2)⁻¹ * f⁻¹)))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [ok, hC] with v hv hc
    have q0 := hv.Q
    rw [e1 _, e2 _, e3 _, e4]
    simp only [ellipticRatioAlgebraicFactor]
    generalize √(firstEllipticRadicandValue c d a b (Real.sin (e + f * v))) = X
    generalize √(secondEllipticRadicandValue c d a b (Real.sin (e + f * v))) = Y
    generalize Heads.realEllipticE _ _ = Z
    have c1 := hc
    field_simp
  · have ht := ok.self_of_nhds
    have c1 := hC.self_of_nhds
    have q0 := ht.Q
    have p0 := ht.P
    have r0 := Real.sqrt_pos.2 ht.rho
    have r1 := Real.sqrt_pos.2 p0
    have r2 := Real.sqrt_pos.2 q0
    have q1 := Real.sq_sqrt p0.le
    have q2 := Real.sq_sqrt q0.le
    have hAB : A = B := by hyp
    simp only [sineOfEllipticAmplitude, secondEllipticRadicandValue, pow_three_halves_real]
    generalize Real.sin (e + f * t) = s at *
    generalize Real.cos (e + f * t) = C at *
    subst hAB
    generalize √(c + d * s) = X at *
    generalize √(a + b * s) = Y at *
    rw [← q2]
    rw [← q1]
    have d1 : a * d + -(b * c) = -(b * c + -(a * d)) := by ring
    have d2 : d * a + -(c * b) = -(b * c + -(a * d)) := by ring
    rw [d2]
    generalize b * c + -(a * d) = D at *
    generalize √(_ * _) = Z at *
    field_simp

set_option maxHeartbeats 1000000 in
/-- RUBI 4.1.3.1 #29 for `c < 0 and b (c - d) < 0`, away from `cos(e + f x) = 0`, over ℝ. -/
theorem rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormNondegenerate.heads rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormNondegenerate .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs he
    subst he
    simp only [DefinedWithPowers, evalWithPowers, true_and

]
    exact eventually_cos_linear_ne_zero _ (by tauto) t
  have K := PowerDerivativeLaws.realWithHeads E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (EllipticEHeadHasItsMeaning.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp [rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormNondegenerate, undefinedAtZerosOf, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE,
    K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" =
      f at *
  casesm* _ ∧ _
  have b0 : b ≠ 0 := by hyp
  have d0 : d ≠ 0 := by hyp
  have f0 : f ≠ 0 := by hyp
  have hC0 : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := hC0
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => Real.sin (e + f * v)) (Real.cos (e + f * v) * f) v ∧
      Real.cos (e + f * v) * f ≠ 0 :=
    hC.mono fun v h => ⟨hasDerivAt_const_add_mul_id.sin, mul_ne_zero h f0⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ c + d * Real.sin (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < c + d * Real.sin (e + f * v) := eventually_linear_pos_of_eventually_nonneg d0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ b * Real.sin (e + f * v) := by
    have : ∀ᶠ v in 𝓝 t, (∃ n, intValue? (3 * 2⁻¹ : ℝ) = some n ∧ (n < 0 → ¬b = 0 ∧ ¬Real.sin (e + f
        * v) = 0)) ∨
        (PowerExtension.realWithHeads E).powDefined (b * Real.sin (e + f * v)) (3 * 2⁻¹) := by hyp
    exact this.mono fun v hv => nonneg_of_pow_three_halves_defined hv
  have hQ : ∀ᶠ v in 𝓝 t, 0 < 0 + b * Real.sin (e + f * v) := eventually_linear_pos_of_eventually_nonneg b0 hk (by simpa using hQ')
  have ok : ∀ᶠ v in 𝓝 t, RatioIsAdmissible c d 0 b (Real.sin (e + f * v)) := by
    filter_upwards [hP, hQ, hC] with v h1 h2 h3
    refine .of_sq_lt_one h1 h2 (sin_sq_lt_one_of_cos_ne_zero h3) ?_ ?_ ?_
    · have : 0 < (c + d) * b⁻¹ := by hyp
      have := inv_pos.2 this
      rw [mul_inv, inv_inv] at this
      linarith
    · have h4 : 0 < (c + d) * b⁻¹ := by hyp
      have h5 : c < 0 := by hyp
      have h6 : c + d ≠ 0 := fun h => by rw [h] at h4; simp at h4
      rw [show (d * 0 + -(c * b)) * (c + d)⁻¹ = -c * ((c + d) * b⁻¹)⁻¹ by
        field_simp; ring]
      exact mul_pos (neg_pos.2 h5) (inv_pos.2 h4)
    · have h4 : b * (c + -d) < 0 := by hyp
      have h5 : c < 0 := by hyp
      have h6 : c + -d ≠ 0 := fun h => by rw [h] at h4; simp at h4
      rw [show (d * 0 + -(c * b)) * (c + -d)⁻¹ = -(-c * -(b * (c + -d))) * ((c + -d)⁻¹) ^ 2 by
        field_simp; ring]
      have := mul_pos (mul_pos (neg_pos.2 h5) (neg_pos.2 h4)) (pow_pos (abs_pos.2 (inv_ne_zero h6))
          2)
      rw [sq_abs] at this
      linarith
  have t0 := ok.self_of_nhds.add_ne_zero_of_numerator
  have t1 := ok.self_of_nhds.sub_ne_zero_of_numerator
  have z0 : 0 < (c + d) * b⁻¹ := by hyp
  have e1 : ∀ (u : ℝ) (hu : Real.sin u ≠ 0), c * (1 + -RealFunctions.csc u) * (c + d)⁻¹ = firstEllipticRadicandValue c d 0 b
      (Real.sin u) := fun u hu => by
    unfold firstEllipticRadicandValue RealFunctions.csc; field_simp; ring
  have e2 : ∀ (u : ℝ) (hu : Real.sin u ≠ 0), c * (1 + RealFunctions.csc u) * (c + -d)⁻¹ = secondEllipticRadicandValue c d 0 b
      (Real.sin u) := fun u hu => by
    unfold secondEllipticRadicandValue RealFunctions.csc; field_simp; ring
  have ez : √((0 + b) * (c + d)⁻¹) = (√((c + d) * b⁻¹))⁻¹ := by
    rw [← Real.sqrt_inv]; congr 1; field_simp; ring
  have e3 : ∀ (u : ℝ) (hu : Real.sin u ≠ 0), √(c + d * Real.sin u) * (√(b * Real.sin u))⁻¹ * (√((c +
      d) * b⁻¹))⁻¹ = sineOfEllipticAmplitude c d 0 b (Real.sin u) := fun u hu => by
    rw [sineOfEllipticAmplitude, ez, zero_add]; ring
  have e4 : (-d + -c) * (c + -d)⁻¹ = ellipticParameterOfRatio c d 0 b := by
    unfold ellipticParameterOfRatio
    simp only [zero_add]; field_simp; ring
  have hS0 : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0 := hQ.mono fun v hv h => by
    rw [h] at hv; simp at hv
  have h' : ∀ᶠ v in 𝓝 t, 0 < c + d * Real.sin (e + f * v) ∧
      0 < b * Real.sin (e + f * v) ∧
      Real.cos (e + f * v) ≠ 0 ∧
      0 < c * (1 + -RealFunctions.csc (e + f * v)) * (c + d)⁻¹ ∧
      0 < c * (1 + RealFunctions.csc (e + f * v)) * (c + -d)⁻¹ ∧
      -1 ≤ √(c + d * Real.sin (e + f * v)) * (√(b * Real.sin (e + f * v)))⁻¹ * (√((c + d) * b⁻¹))⁻¹
          ∧
      √(c + d * Real.sin (e + f * v)) * (√(b * Real.sin (e + f * v)))⁻¹ * (√((c + d) * b⁻¹))⁻¹ ≤ 1 ∧
      Heads.RealEllipticEDomain (Real.arcsin (√(c + d * Real.sin (e + f * v)) * (√(b * Real.sin (e +
          f * v)))⁻¹ * (√((c + d) * b⁻¹))⁻¹)) ((-d + -c) * (c + -d)⁻¹) ∧
      Real.sin (e + f * v) ≠ 0 := by
    filter_upwards [ok, hC, hS0] with v hv hc hs
    exact ⟨hv.P,
      by simpa using hv.Q,
      hc,
      by rw [e1 _ hs]; exact hv.r1,
      by rw [e2 _ hs]; exact hv.r2,
      by rw [e3 _ hs]; exact hv.sineOfEllipticAmplitude_mem_Icc.1,
      by rw [e3 _ hs]; exact hv.sineOfEllipticAmplitude_mem_Icc.2,
      by rw [e3 _ hs, e4]; exact hv.realEllipticEDomain,
      hs⟩
  have u1 := ok.self_of_nhds.add_ne_zero_of_numerator
  have u2 := ok.self_of_nhds.sub_ne_zero_of_numerator
  have u4 := ok.self_of_nhds.rho
  refine ⟨by ell_dom h', ?_⟩
  have main := (hasDerivAt_ellipticE_of_ratio (C := fun v => Real.cos (e + f * v)) (ε := 1) hk.self_of_nhds.1
    (by fun_prop) hC.self_of_nhds (fun v _ => by linear_combination Real.sin_sq_add_cos_sq (e + f *
        v)) (by norm_num) ok).const_mul
      (-(2 * A * (c + -d) * √((c + d) * b⁻¹) * ((c ^ 2)⁻¹ * f⁻¹ * (b ^ 2)⁻¹)))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [ok, hC, hS0] with v hv hc hs
    have q0 := hv.Q
    rw [e1 _ hs, e2 _ hs, e3 _ hs, e4]
    simp only [ellipticRatioAlgebraicFactor, Real.tan_eq_sin_div_cos, zero_add]
    generalize √(firstEllipticRadicandValue c d 0 b (Real.sin (e + f * v))) = X
    generalize √(secondEllipticRadicandValue c d 0 b (Real.sin (e + f * v))) = Y
    generalize Heads.realEllipticE _ _ = Z
    have c1 := hc
    field_simp
  · have ht := ok.self_of_nhds
    have c1 := hC.self_of_nhds
    have s0 := hS0.self_of_nhds
    have q0 := ht.Q
    have p0 := ht.P
    have r0 := Real.sqrt_pos.2 ht.rho
    have r1 := Real.sqrt_pos.2 p0
    have r2 := Real.sqrt_pos.2 q0
    have q1 := Real.sq_sqrt p0.le
    have q2 := Real.sq_sqrt q0.le
    have hAB : A = B := by hyp
    simp only [sineOfEllipticAmplitude, secondEllipticRadicandValue, pow_three_halves_real, ez]
    rw [ez] at r0
    simp only [zero_add] at *
    generalize Real.sin (e + f * t) = s at *
    generalize Real.cos (e + f * t) = C at *
    subst hAB
    generalize √(c + d * s) = X at *
    generalize √(b * s) = Y at *
    obtain rfl : s = Y ^ 2 / b := by rw [q2]; field_simp
    rw [← q1]
    generalize √(_ * _) = Z at *
    have zz : Z ≠ 0 := (inv_pos.1 r0).ne'
    field_simp
    ring

end

end OSR.Rubi
