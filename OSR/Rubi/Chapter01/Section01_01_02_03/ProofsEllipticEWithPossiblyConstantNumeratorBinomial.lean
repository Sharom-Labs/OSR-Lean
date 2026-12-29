module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules008To052
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticArc
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # Elliptic E with a possibly constant numerator binomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- A chart using the written Gauss or elliptic arguments even when a quadratic factor is constant. -/
def rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormWithPossiblyConstantNumerator : CalculusRule := { rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm with
  id := "integration.rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormWithPossiblyConstantNumerator"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:33"
  conditions := [.ge (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormWithPossiblyConstantNumerator.heads : List HeadSemantics := rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.heads

theorem rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormWithPossiblyConstantNumerator_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormWithPossiblyConstantNumerator.heads rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormWithPossiblyConstantNumerator .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (EllipticEHeadHasItsMeaning.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormWithPossiblyConstantNumerator, rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t) t := by
    rw [show A = fun v => a + b * v ^ 2 from funext fun v => (hA v).symm]
    exact ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).congr_deriv (by simp; ring)
  obtain ⟨C, hC⟩ : ∃ f : ℝ → ℝ, ∀ v, c + d * v ^ 2 = f v := ⟨_, fun _ => rfl⟩
  have dC : HasDerivAt C (2 * d * t) t := by
    rw [show C = fun v => c + d * v ^ 2 from funext fun v => (hC v).symm]
    exact ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).congr_deriv (by simp; ring)
  simp only [hA, hC] at hF ⊢
  obtain ⟨⟨-, hba'⟩, ⟨-, hdc⟩, a0, c0, d0⟩ := hcs
  have hba : 0 ≤ b * a⁻¹ := by
    rcases hba' with hb | hb | ha
    · exact hb.le
    · simp [hb]
    · exact (a0 ha).elim
  obtain ⟨h1, h2, h3⟩ := hF
  simp only [pow_three_halves_real] at h3 ⊢
  have h2 : ∀ᶠ v in 𝓝 t, 0 < C v := (h2.and h3).mono fun v hv =>
    lt_of_le_of_ne (nonneg_of_pow_three_halves_defined hv.1) fun h =>
      ne_zero_of_or_pow_neg_one_defined_real hv.2 id (by rw [← h]; simp)
  have h : ∀ᶠ v in 𝓝 t, 0 < A v ∧ 0 < C v := by
    have h4 : ∀ᶠ v in 𝓝 t, 0 < A v := by
      simp only [← hA] at h1 ⊢
      by_cases b0 : b = 0
      · simp only [b0, zero_mul, add_zero] at h1 ⊢
        exact .of_forall fun _ => lt_of_le_of_ne h1.self_of_nhds (Ne.symm a0)
      · exact eventually_add_mul_sq_pos_of_nonneg a0 b0 h1
    exact h4.and h2
  obtain ⟨pA, pC⟩ := h.self_of_nhds
  have ha : 0 < a := by
    by_contra hn
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 hn) a0
    have hb : b ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hba ha.le
      rwa [inv_mul_cancel_right₀ a0] at this
    have := hA t; nlinarith [sq_nonneg t]
  have hc : 0 < c := by
    by_contra hn
    have hc : c < 0 := lt_of_le_of_ne (not_lt.1 hn) c0
    have hd : d < 0 := by
      have := mul_neg_of_pos_of_neg hdc hc
      rwa [inv_mul_cancel_right₀ c0] at this
    have := hC t; nlinarith [sq_nonneg t]
  have hq2 := Real.sq_sqrt hdc.le
  have hq := Real.sqrt_pos.2 hdc
  generalize √(d * c⁻¹) = q at *
  have e1 : ∀ v, 1 + (1 - (1 + -(b * c * (d⁻¹ * a⁻¹)))) * (q * v) ^ 2 = A v / a := fun v => by
    rw [← hA, mul_pow, hq2]; field_simp; ring
  have e2 : ∀ v, 1 + (q * v) ^ 2 = C v / c := fun v => by
    rw [← hC, mul_pow, hq2]; field_simp
  have dq : HasDerivAt (fun v => q * v) q t := by simpa using (hasDerivAt_id t).const_mul q
  have hs : ∀ v, 0 < A v ∧ 0 < C v → √(c * A v * ((C v)⁻¹ * a⁻¹)) = √c * √(A v) / (√(C v) * √a) :=
    fun v hv => by
      rw [show c * A v * ((C v)⁻¹ * a⁻¹) = c * A v / (C v * a) by field_simp,
        Real.sqrt_div (by have := hv.1; positivity), Real.sqrt_mul hc.le, Real.sqrt_mul hv.2.le]
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (Real.arctan (q * v))
      (1 + -(b * c * (d⁻¹ * a⁻¹))) := h.mono fun v hv =>
    realEllipticDomain_arctan (by rw [e1]; exact div_pos hv.1 ha)
  have hdm := hdm.mono fun v hv => Or.inr (a := 1 + -(b * c * (d⁻¹ * a⁻¹)) ≤ 1) hv
  refine ⟨by ell_dom h, ?_⟩
  refine (((hasDerivAt_ellipticE_arctan_real (m := 1 + -(b * c * (d⁻¹ * a⁻¹))) (w := fun v => q * v)
    (by rw [e1]; exact div_pos pA ha) dq).const_mul (√a * (√c)⁻¹ * q⁻¹ * c⁻¹)).congr_of_eventuallyEq
      (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have := hv.1
    have := hv.2
    rw [hs v hv]
    field_simp
  · rw [e1, e2, Real.sqrt_div pA.le, Real.sqrt_div pC.le]
    have := Real.sq_sqrt pC.le
    field_simp
    linear_combination this


theorem rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormWithPossiblyConstantNumerator_instance_real :
    let env : String → ℝ := fun k => if k = "b" then 0 else 1
    (∀ c ∈ rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormWithPossiblyConstantNumerator.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormWithPossiblyConstantNumerator.body := by
  norm_num [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormWithPossiblyConstantNumerator, rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff,
    Real.rpow_neg_one, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]

end OSR.Rubi
