module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules073To081
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules083To088
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticRatio
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # Written real elliptic ratios on the interior sine chart

On `|sin| < 1`, the signs of the two auxiliary radicands are
exactly the determinant signs at the corresponding pair of endpoints.
The other pair can have equal squares: this makes the elliptic
parameter zero without affecting either radical test.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

def rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormOnWrittenRatioChart : CalculusRule := { rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormNondegenerate with
  id := "integration.rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormOnWrittenRatioChart"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:85"
  conditions := [.gt (.app2 .mul (.app2 .add (.var "c") (.var "d")) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))) (.int 0),
    .ne (.var "f") (.int 0),
    .gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))] }

noncomputable def rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormOnWrittenRatioChart.heads : List HeadSemantics := rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormNondegenerate.heads

set_option maxHeartbeats 1000000 in
theorem rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormOnWrittenRatioChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormOnWrittenRatioChart.heads rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormOnWrittenRatioChart .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormOnWrittenRatioChart, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs he
    subst he
    simp only [DefinedWithPowers, evalWithPowers, true_and]
    exact eventually_cos_linear_ne_zero _ (by tauto) t
  have K := PowerDerivativeLaws.realWithHeads E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE).dom
  simp [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormOnWrittenRatioChart, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormNondegenerate, undefinedAtZerosOf, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvF, hdF,
    K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  casesm* _ ∧ _
  have f0 : f ≠ 0 := by hyp
  have hC0 : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := hC0
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => Real.sin (e + f * v)) (Real.cos (e + f * v) * f) v ∧
      Real.cos (e + f * v) * f ≠ 0 :=
    hC.mono fun v h => ⟨hasDerivAt_const_add_mul_id.sin, mul_ne_zero h f0⟩
  have hn : b * c + -(a * d) ≠ 0 := by
    have h : 0 < (b * c + -(a * d)) * (a + b)⁻¹ := by hyp
    intro hz
    simp [hz] at h
  have hInv : ∀ᶠ v in 𝓝 t,
      (√(a + b * Real.sin (e + f * v)) ≠ 0 ∧ √(c + d * Real.sin (e + f * v)) ≠ 0) ∨
      (PowerExtension.realWithHeads E).powDefined
        (√(a + b * Real.sin (e + f * v)) * √(c + d * Real.sin (e + f * v))) (-1) := by hyp
  have hPos := hInv.mono fun _ h => by
    have hn := ne_zero_of_or_pow_neg_one_defined_real h (fun h => mul_ne_zero h.1 h.2)
    exact And.intro (pos_of_sqrt_ne (left_ne_zero_of_mul hn)) (pos_of_sqrt_ne (right_ne_zero_of_mul hn))
  have ok : ∀ᶠ v in 𝓝 t, RatioIsAdmissible a b c d (Real.sin (e + f * v)) := by
    filter_upwards [hPos, hC] with v hv h3
    refine .of_sq_lt_one hv.1 hv.2 (sin_sq_lt_one_of_cos_ne_zero h3) ?_ ?_ ?_
    · assumption
    · assumption
    · assumption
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
  have h' : ∀ᶠ v in 𝓝 t, 0 < a + b * Real.sin (e + f * v) ∧
      0 < c + d * Real.sin (e + f * v) ∧
      Real.cos (e + f * v) ≠ 0 ∧
      0 < (b * c + -(a * d)) * (1 + -Real.sin (e + f * v)) * ((c + d * Real.sin (e + f * v))⁻¹ * (a
          + b)⁻¹) ∧
      0 < (a * d + -(b * c)) * (1 + Real.sin (e + f * v)) * ((c + d * Real.sin (e + f * v))⁻¹ * (a +
          -b)⁻¹) ∧
      -1 ≤ √((c + d) * (a + b)⁻¹) * √(a + b * Real.sin (e + f * v)) * (√(c + d * Real.sin (e + f *
          v)))⁻¹ ∧
      √((c + d) * (a + b)⁻¹) * √(a + b * Real.sin (e + f * v)) * (√(c + d * Real.sin (e + f * v)))⁻¹
          ≤ 1 ∧
      Heads.RealEllipticDomain (Real.arcsin (√((c + d) * (a + b)⁻¹) * √(a + b * Real.sin (e + f *
          v)) * (√(c + d * Real.sin (e + f * v)))⁻¹)) ((a + b) * (c + -d) * ((c + d)⁻¹ * (a +
          -b)⁻¹)) := by
    filter_upwards [ok, hC] with v hv hc
    exact ⟨hv.P,
      hv.Q,
      hc,
      by rw [e1 _]; exact hv.r1,
      by rw [e2 _]; exact hv.r2,
      by rw [e3 _]; exact hv.sineOfEllipticAmplitude_mem_Icc.1,
      by rw [e3 _]; exact hv.sineOfEllipticAmplitude_mem_Icc.2,
      by rw [e3 _, e4]; exact hv.dom⟩
  have u1 := ok.self_of_nhds.add_ne_zero_of_numerator
  have u2 := ok.self_of_nhds.sub_ne_zero_of_numerator
  have u3 := ok.self_of_nhds.cd
  have u4 := ok.self_of_nhds.rho
  refine ⟨by ell_dom h', ?_⟩
  have main := (hasDerivAt_ellipticF_of_ratio (C := fun v => Real.cos (e + f * v)) (ε := 1) hk.self_of_nhds.1
    (by fun_prop) hC.self_of_nhds (fun v _ => by linear_combination Real.sin_sq_add_cos_sq (e + f *
        v)) (by norm_num) ok).const_mul
      (2 * (√((c + d) * (a + b)⁻¹))⁻¹ * ((b * c + -(a * d))⁻¹ * f⁻¹))
  refine (main.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [ok, hC] with v hv hc
    have q0 := hv.Q
    rw [e1 _, e2 _, e3 _, e4]
    simp only [ellipticRatioAlgebraicFactor]
    generalize √(firstEllipticRadicandValue a b c d (Real.sin (e + f * v))) = X
    generalize √(secondEllipticRadicandValue a b c d (Real.sin (e + f * v))) = Y
    generalize Heads.realEllipticF _ _ = Z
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
    simp only [sineOfEllipticAmplitude]
    generalize Real.sin (e + f * t) = s at *
    generalize Real.cos (e + f * t) = C at *
    generalize √(a + b * s) = X at *
    generalize √(c + d * s) = Y at *
    rw [← q1]
    have d1 : a * d + -(b * c) = -(b * c + -(a * d)) := by ring
    have d2 : d * a + -(c * b) = -(b * c + -(a * d)) := by ring
    generalize b * c + -(a * d) = D at *
    generalize √(_ * _) = Z at *
    field_simp

def rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormOnWrittenRatioChart : CalculusRule := { rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormNondegenerate with
  id := "integration.rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormOnWrittenRatioChart"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:78"
  conditions := [.gt (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.app2 .add (.var "c") (.var "d")) (.int (-1)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.int 0) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.app2 .add (.var "c") (.var "d")) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "d"))) (.int (-1)))) (.int 0)] }

noncomputable def rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormOnWrittenRatioChart.heads : List HeadSemantics := rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormNondegenerate.heads

set_option maxHeartbeats 1000000 in
theorem rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormOnWrittenRatioChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormOnWrittenRatioChart.heads rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormOnWrittenRatioChart .real := by
  refine ⟨ellipticPi_allHeadsHaveMeaning_real, fun E hE => ⟨fun env hcs t _ e he => ?_,
    fun env hcs t hF => ?_⟩⟩
  · simp [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormOnWrittenRatioChart, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs he
    subst he
    simp only [DefinedWithPowers, evalWithPowers, true_and]
    exact eventually_cos_linear_ne_zero _ (by tauto) t
  have K := PowerDerivativeLaws.realWithHeads E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormOnWrittenRatioChart, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormNondegenerate, undefinedAtZerosOf, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvPi, hdPi,
    K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real,
    intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  casesm* _ ∧ _
  have f0 : f ≠ 0 := by hyp
  have d0 : d ≠ 0 := by hyp
  have hn : b * c + -(a * d) ≠ 0 := by
    have h : (b * c + -(a * d)) * (c + -d)⁻¹ > 0 := by hyp
    intro hz
    simp [hz] at h
  have hC0 : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := by hyp
  have hC : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 := hC0
  have hk : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => Real.sin (e + f * v)) (Real.cos (e + f * v) * f) v ∧
      Real.cos (e + f * v) * f ≠ 0 :=
    hC.mono fun v h => ⟨hasDerivAt_const_add_mul_id.sin, mul_ne_zero h f0⟩
  have hP' : ∀ᶠ v in 𝓝 t, 0 ≤ c + d * Real.sin (e + f * v) := by hyp
  have hP : ∀ᶠ v in 𝓝 t, 0 < c + d * Real.sin (e + f * v) := eventually_linear_pos_of_eventually_nonneg d0 hk hP'
  have hQ' : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * Real.sin (e + f * v) := by hyp
  have hQ : ∀ᶠ v in 𝓝 t, 0 < a + b * Real.sin (e + f * v) := by
    by_cases hb : b = 0
    · have h : 0 < (a + b) * (c + d)⁻¹ := by hyp
      have ha : a ≠ 0 := by intro ha; simp [ha, hb] at h
      filter_upwards [hQ'] with v hv
      simpa [hb] using lt_of_le_of_ne (by simpa [hb] using hv : 0 ≤ a) (Ne.symm ha)
    · exact eventually_linear_pos_of_eventually_nonneg hb hk hQ'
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
  have eN : ∀ᶠ v in 𝓝 t, 1 - b * (c + d) * ((a + b)⁻¹ * d⁻¹) * sineOfEllipticAmplitude c d a b (Real.sin (e + f * v))
      ^ 2 = (a * d + -(b * c)) / (d * (a + b * Real.sin (e + f * v))) ∧ (a * d + -(b * c)) / (d * (a
      + b * Real.sin (e + f * v))) ≠ 0 := by
    filter_upwards [ok, hC] with v hv hs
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
      Heads.RealEllipticPiDomain (b * (c + d) * ((a + b)⁻¹ * d⁻¹)) (Real.arcsin (√((a + b) * (c +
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
        v)) (by norm_num) ok (n := b * (c + d) * ((a + b)⁻¹ * d⁻¹)) eN.self_of_nhds.1
        eN.self_of_nhds.2).const_mul
      (2 * (√((a + b) * (c + d)⁻¹))⁻¹ * (f⁻¹ * d⁻¹))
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
    rw [d1]
    rw [d2]
    generalize b * c + -(a * d) = D at *
    generalize √(_ * _) = Z at *
    field_simp

/-- Equal squared coefficients in the opposite pair give elliptic parameter zero. -/
def sine_ratio_rule081_sample (s : String) : ℝ :=
  if s = "e" then 0 else if s = "c" then 2 else if s = "d" then 3 else 1

theorem rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormOnWrittenRatioChart_instance :
    let r := rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormOnWrittenRatioChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real sine_ratio_rule081_sample c) ∧
      DefinedWithPowers .real PowerExtension.real (Function.update sine_ratio_rule081_sample "x" 0)
        (undefinedAtZerosOf r.body r.excluded) := by
  have hs : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  norm_num [rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormOnWrittenRatioChart, rubi04_01_02_01Rule081SqrtOfLinearInSinOverSqrtOfLinearInSinClosedFormNondegenerate, sine_ratio_rule081_sample, undefinedAtZerosOf,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, intValue?_two_real, hs]

/-- Equal squared coefficients in the opposite pair give elliptic parameter zero. -/
def sine_ratio_rule088_sample (s : String) : ℝ :=
  if s = "e" then 0 else if s = "a" then 2 else if s = "b" then 3 else 1

theorem rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormOnWrittenRatioChart_instance :
    let r := rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormOnWrittenRatioChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real sine_ratio_rule088_sample c) ∧
      DefinedWithPowers .real PowerExtension.real (Function.update sine_ratio_rule088_sample "x" 0)
        (undefinedAtZerosOf r.body r.excluded) := by
  have hs : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  norm_num [rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormOnWrittenRatioChart, rubi04_01_02_01Rule088OneOverTwoSqrtsOfLinearInSinClosedFormNondegenerate, sine_ratio_rule088_sample, undefinedAtZerosOf,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, intValue?_two_real, hs]

end OSR.Rubi
