module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # Real folded elliptic E of a quartic, including its double root

The folded amplitude stays within the real Legendre domain under the stated sign guards.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology
/-- The real E is defined up to and including parameter 1. -/
def rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtLegendreParameterAtMostOne : CalculusRule := { rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate with
  id := "integration.rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtLegendreParameterAtMostOne"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:85"
  conditions := [.gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .gt (.var "a") (.int 0),
    .eq (.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)))) (.int 0),
    .or (.ge (.var "b") (.int 0)) (.ge (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")) (.pow (.var "b") (.int 2)))] }

noncomputable def rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtLegendreParameterAtMostOne.heads : List HeadSemantics := rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate.heads

theorem rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtLegendreParameterAtMostOne_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtLegendreParameterAtMostOne.heads rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtLegendreParameterAtMostOne .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (EllipticEHeadHasItsMeaning.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAtLegendreParameterAtMostOne, rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨⟨-, hba⟩, ha, ⟨-, hed⟩, hdb⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  have pA := h.self_of_nhds
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := exists_pow_one_fourth_eq_real (E := E) hba
  simp only [hqe] at *
  have hc' : c = a * q ^ 4 := by rw [hq4]; field_simp
  have hc : 0 < c := by rw [hc']; positivity
  set m := 2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹)) with hmdef
  have hscale : b * q ^ 2 * (c⁻¹ * 4⁻¹) = b / (4 * a * q ^ 2) := by rw [hc']; field_simp
  have ee (v : ℝ) : A v = a * ((1 + (q * v) ^ 2) ^ 2 - 4 * m * (q * v) ^ 2) := by
    rw [← hA, hmdef, hscale, hc']; field_simp; ring
  have hm : m ≤ 1 := by
    have hB : -(2 * a * q ^ 2) ≤ b := by
      have h0 : 0 < 2 * a * q ^ 2 := by positivity
      rcases hdb with hdb | hdb
      · rcases hdb with hdb | hdb <;> linarith
      · have hb : b ^ 2 ≤ (2 * a * q ^ 2) ^ 2 := by
          rw [hc'] at hdb
          rcases hdb with hdb | hdb <;> nlinarith
        have habs := abs_le_of_sq_le_sq' hb h0.le
        exact habs.1
    have hquot : -(1 / 2) ≤ b / (4 * a * q ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    rw [hmdef, hscale]; linarith
  have hs := h.mono fun v hv => (sqrt_quartic_mul_inv_one_add_sq_sq (q := q) ha hv).1
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticEDomain (2 * Real.arctan (q * v)) m :=
    .of_forall fun _ => .inl hm
  have he : e = -d * q ^ 2 := by linear_combination hed
  refine ⟨by ell_dom h, ?_⟩
  have dP : HasDerivAt (fun v => 1 + q ^ 2 * v ^ 2) (2 * q ^ 2 * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul (q ^ 2)).const_add 1).congr_deriv (by simp; ring)
  have pP : 0 < 1 + q ^ 2 * t ^ 2 := by positivity
  refine ((((((hasDerivAt_id' t).fun_mul (dA.sqrt pA.ne')).fun_mul
      (dP.fun_inv pP.ne')).const_mul (-(d * a⁻¹))).fun_add
    ((hasDerivAt_ellipticE_two_mul_arctan ha pA (ee t)).const_mul (d * (√a * q)⁻¹))).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(sqrt_quartic_mul_inv_one_add_sq_sq ha hv).2]
    have := Real.sqrt_pos.2 hv
    field_simp
  · have q1 := Real.sq_sqrt pA.le
    have q2 := Real.sq_sqrt ha.le
    have := Real.sqrt_pos.2 pA
    have s0 := Real.sqrt_pos.2 ha
    rw [he]
    generalize √(A t) = X at *
    generalize √a = s at *
    rw [← q2, mul_pow]
    field_simp
    rw [q1, ← hA, hc', q2]
    ring


end OSR.Rubi
