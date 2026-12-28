module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # The weighted quartic real elliptic primitive at the unit parameter -/

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology
/-- The real E permits the limiting Legendre parameter 1. -/
def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne : CalculusRule := { rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:49"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.var "d") (.int 0),
    .gt (.int 0) (.var "e"),
    .ge (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "e"))) (.int 0)] }

noncomputable def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne.heads : List HeadSemantics := rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.heads


theorem rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne.heads rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (EllipticEHeadHasItsMeaning.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp [rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne, rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hab, ha, hd, he0, hbd⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 ≤ A v ∧ 0 < d + e * v ^ 2 := by
    filter_upwards [h1, h2.2] with v hv hD
    exact ⟨hv, pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hD id)⟩
  obtain ⟨k, hk⟩ : ∃ k, e * d⁻¹ = -k := ⟨-(e * d⁻¹), (neg_neg _).symm⟩
  have hk0 : 0 < k := by
    have := mul_neg_of_neg_of_pos he0 (inv_pos.2 hd)
    linarith
  have he : e = -k * d := by rw [← hk]; field_simp
  subst he
  have hc : c = -(b * k) := by
    have : d * (c + b * k) = 0 := by linear_combination hab
    linarith [(mul_eq_zero.1 this).resolve_left hd.ne']
  have hm : b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹)) ≤ 1 := by
    rw [show b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹)) = -b / (4 * a * k) by field_simp,
      div_le_one (by positivity)]
    have hh : 0 ≤ d * (b + 4 * a * k) := by
      rcases hbd with hbd | hbd
      · exact le_of_lt (by nlinarith only [hbd])
      · exact Eq.le (by linear_combination -hbd)
    linarith [(mul_nonneg_iff_of_pos_left hd).1 hh]
  have hq2 := Real.sq_sqrt hk0.le
  have hq := Real.sqrt_pos.2 hk0
  have hD : ∀ v, d + -k * d * v ^ 2 = d * (1 - (√k * v) ^ 2) := fun v => by rw [mul_pow, hq2]; ring
  have p1 : ∀ v, 0 < d + -k * d * v ^ 2 → 0 < 1 - (√k * v) ^ 2 := fun v hv => by
    rw [hD] at hv; exact pos_of_mul_pos_right hv hd.le
  simp only [hk, neg_neg] at *
  have hle := h.mono fun v hv => neg_one_le_and_le_one_of_sq_eq (y := √k * v) rfl (p1 v hv.2).le
  have hl1 := hle.mono fun v hv => hv.1
  have hl2 := hle.mono fun v hv => hv.2
  obtain ⟨pA, pD⟩ := h.self_of_nhds
  have dq : HasDerivAt (fun v => √k * v) √k t := by simpa using (hasDerivAt_id t).const_mul √k
  have das := (hasDerivAt_arcsin_of_sq (w := fun v => √k * v) dq rfl (p1 t pD)).const_mul 2
  have hS : 1 - b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹)) * Real.sin (2 * Real.arcsin (√k * t)) ^ 2 =
      A t / a := by
    rw [Real.sin_two_mul, mul_pow, mul_pow, Real.sin_arcsin hl1.self_of_nhds hl2.self_of_nhds,
      Real.cos_arcsin, Real.sq_sqrt (p1 t pD).le, mul_pow, hq2, ← hA, hc]
    field_simp
    ring
  have hdE : ∀ᶠ v in 𝓝 t, Heads.RealEllipticEDomain (2 * Real.arcsin (√k * v))
      (b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹))) := .of_forall fun _ => Or.inl hm
  refine ⟨by ell_dom h, ?_⟩
  refine ((hasDerivAt_realEllipticE_comp (g := fun v => 2 * Real.arcsin (√k * v)) das hS).const_mul _).congr_deriv ?_
  rw [hD, Real.sqrt_mul hd.le, Real.sqrt_div pA]
  have := Real.sqrt_pos.2 (p1 t pD)
  have q1 := Real.sq_sqrt ha.le
  have := Real.sqrt_pos.2 ha
  field_simp


/-- At unit parameter the written primitive is defined, including at zero amplitude. -/
theorem rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne_instance_real :
    let env : String → ℝ := fun v => if v = "b" then -4 else if v = "c" then 4 else if v = "e" then -1 else 1
    (∀ c ∈ rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne.body := by
  norm_num [rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtLegendreParameterAtMostOne,
    rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Function.update,
    PowerDerivativeLaws.real.pow_two, pow_four_real, pow_four_defined_iff_true,
    FieldInterpretation.real, PowerExtension.real, intValue?_two_real]

end

end OSR.Rubi
