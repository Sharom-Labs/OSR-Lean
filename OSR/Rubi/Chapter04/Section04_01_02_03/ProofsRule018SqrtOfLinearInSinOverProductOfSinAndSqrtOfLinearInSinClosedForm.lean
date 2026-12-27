module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules010To018
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticRatio
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.3: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals over ℝ whose amplitude is the inverse sine of the square root of a
quotient, away from the points where the result divides by zero (`OSR/Toolkit/EllipticRatio.lean`).
-/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI 4.1.2.3 #18 for `(a + b)/(c + d) > 0` and `(b c - a d)/(c + d) < 0 < (b c - a d)/(c - d)`,
away from `cos(e + f x) = 0`, over ℝ. -/
theorem rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedFormNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedFormNondegenerate.heads rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedFormNondegenerate .real := by
  refine ⟨ellipticPi_allHeadsHaveMeaning_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs he
    subst he
    simp only [DefinedWithPowers, evalWithPowers, true_and]
    exact eventually_cos_linear_ne_zero _ (by tauto) t
  have K := PowerDerivativeLaws.realWithHeads E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rubi04_01_02_03Rule018SqrtOfLinearInSinOverProductOfSinAndSqrtOfLinearInSinClosedFormNondegenerate, undefinedAtZerosOf, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvPi, hdPi,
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
  have hC : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := hC0
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => Real.sin (e + f * v)) (Real.cos (e + f * v) * f) v ∧
      Real.cos (e + f * v) * f ≠ 0 :=
    hC.mono fun v h => ⟨hasDerivAt_const_add_mul_id.sin, mul_ne_zero h f0⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ c + d * Real.sin (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < c + d * Real.sin (e + f * v) := eventually_linear_pos_of_eventually_nonneg d0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * Real.sin (e + f * v) := by hyp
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
  have hS0 : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) ≠ 0 := by
    have : ∀ᶠ v in 𝓝 t, Real.sin (e + f * v) * √(c + d * Real.sin (e + f * v)) ≠ 0 := by
      have h : ∀ᶠ v in 𝓝 t, (¬Real.sin (e + f * v) = 0 ∧ ¬√(c + d * Real.sin (e + f * v)) = 0) ∨
        (PowerExtension.realWithHeads E).powDefined (Real.sin (e + f * v) * √(c + d * Real.sin (e + f * v)))
            (-1) := by hyp
      exact h.mono fun v hv => ne_zero_of_or_pow_neg_one_defined_real hv fun h => mul_ne_zero h.1 h.2
    exact this.mono fun v hv => left_ne_zero_of_mul hv
  have eN : ∀ᶠ v in 𝓝 t, 1 - a * (c + d) * ((a + b)⁻¹ * c⁻¹) * sineOfEllipticAmplitude c d a b (Real.sin (e + f * v))
      ^ 2 = (b * c + -(a * d)) * Real.sin (e + f * v) / (c * (a + b * Real.sin (e + f * v))) ∧ (b *
      c + -(a * d)) * Real.sin (e + f * v) / (c * (a + b * Real.sin (e + f * v))) ≠ 0 := by
    filter_upwards [ok, hS0] with v hv hs
    have k0 := hs
    have q0 := hv.Q
    have s0 := hv.add_ne_zero_of_numerator
    have s1 := hv.cd
    rw [hv.sineOfEllipticAmplitude_sq]
    generalize Real.sin (e + f * v) = s at *
    refine ⟨?_, ?_⟩
    · field_simp
      ring
    · have := hn; have h9 : a * d + -(b * c) ≠ 0 := fun h => hn (by linarith)
      refine div_ne_zero ?_ ?_ <;> positivity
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
      Heads.RealEllipticPiDomain (a * (c + d) * ((a + b)⁻¹ * c⁻¹)) (Real.arcsin (√((a + b) * (c +
          d)⁻¹) * √(c + d * Real.sin (e + f * v)) * (√(a + b * Real.sin (e + f * v)))⁻¹)) ((a + -b)
          * (c + d) * ((c + -d)⁻¹ * (a + b)⁻¹)) := by
    filter_upwards [ok, hC, eN] with v hv hc hn2
    exact ⟨hv.P,
      hv.Q,
      hc,
      by rw [e1 _]; exact hv.r1,
      by rw [e2 _]; exact hv.r2,
      by rw [e3 _]; exact hv.sineOfEllipticAmplitude_mem_Icc.1,
      by rw [e3 _]; exact hv.sineOfEllipticAmplitude_mem_Icc.2,
      by rw [e3 _, e4]; exact ⟨hv.dom, by rw [hv.sin_arcsin_sineOfEllipticAmplitude_sq, hn2.1]; exact hn2.2, fun _ => hv.abs_lt⟩⟩
  have u1 := ok.self_of_nhds.add_ne_zero_of_numerator
  have u2 := ok.self_of_nhds.sub_ne_zero_of_numerator
  have u3 := ok.self_of_nhds.cd
  have u4 := ok.self_of_nhds.rho
  refine ⟨by ell_dom h', ?_⟩
  have main := (hasDerivAt_ellipticPi_of_ratio (C := fun v => Real.cos (e + f * v)) (ε := 1) hk.self_of_nhds.1
    (by fun_prop) hC.self_of_nhds (fun v _ => by linear_combination Real.sin_sq_add_cos_sq (e + f *
        v)) (by norm_num) ok (n := a * (c + d) * ((a + b)⁻¹ * c⁻¹)) eN.self_of_nhds.1
        eN.self_of_nhds.2).const_mul
      (-(2 * (√((a + b) * (c + d)⁻¹))⁻¹ * (f⁻¹ * c⁻¹)))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [ok, hC] with v hv hc
    have q0 := hv.Q
    rw [e1 _, e2 _, e3 _, e4]
    simp only [ellipticRatioAlgebraicFactor]
    generalize √(firstEllipticRadicandValue c d a b (Real.sin (e + f * v))) = X
    generalize √(secondEllipticRadicandValue c d a b (Real.sin (e + f * v))) = Y
    generalize Heads.realEllipticPi _ _ _ = Z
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
    simp only [sineOfEllipticAmplitude]
    generalize Real.sin (e + f * t) = s at *
    generalize Real.cos (e + f * t) = C at *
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

end

end OSR.Rubi
