module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedLocallyConstantFactor
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Positive real charts for square-root scale factors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_sqrt_scale_factors {d x : ℝ} (m : ℝ) (hd : 0 < d) (hx : 0 < x) :
    d ^ (m - 2⁻¹) * √(d*x) * (√x)⁻¹ = d ^ m ∧
    d ^ (m + 2⁻¹) * √x * (√(d*x))⁻¹ = d ^ m := by
  rw [Real.sqrt_mul hd.le, Real.sqrt_eq_rpow d, one_div]
  have h := (Real.sqrt_pos.2 hx).ne'
  have k := (Real.rpow_pos_of_pos hd (2⁻¹ : ℝ)).ne'
  constructor
  · calc
      _ = d ^ (m - 2⁻¹) * d ^ (2⁻¹ : ℝ) := by field_simp
      _ = d ^ m := by rw [← Real.rpow_add hd, sub_add_cancel]
  · rw [Real.rpow_add hd]
    field_simp

/-- The square-root ratio is constant at every real point allowed by this chart. -/
def rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale : CalculusRule :=
  { rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:13"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .defined (.app1 .ln (.var "d")), .nint (.var "m")] }

noncomputable def rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale.heads : List HeadSemantics := rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads

theorem rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale.heads
      rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale.heads, rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  slope_values [rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale] at hc ⊢
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hc ⊢
  obtain ⟨hn, hd, hm⟩ := hc
  have hd := exprValue_pos_of_ln_defined_real hd
  slope_values [rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hd
  generalize env "d" = d, env "m" = m, env "n" = n, env "n2" = n2 at *
  subst n2
  refine ⟨d ^ m, .of_forall fun x hF => ?_⟩
  simp only [realWithHeads_pow_defined_iff, realWithHeads_pow_eq, root_two_eq_sqrt_withHeadInterpretation,
    root_two_defined_iff_nonneg_withHeadInterpretation] at hF ⊢
  have hy := RealRule.pos_of_not_int (p := m) hm (by tauto : 0 < d * x ∨ d*x ≠ 0 ∧ ∃ k : ℤ, m = k)
  have hx : 0 < x := pos_of_mul_pos_right hy hd.le
  have hR := (Real.sqrt_pos.2 (mul_pos hd hx)).ne'
  have hX := (Real.sqrt_pos.2 hx).ne'
  refine ⟨by tauto, ⟨⟨.inl hd, hy.le⟩, hx.le, ?_⟩, ?_, ?_⟩
  · assumption
  · convert (real_sqrt_scale_factors m hd hx).1 using 1
    ring_nf
  · rw [Real.mul_rpow hd.le hx.le]
    ring

/-- The square-root ratio is constant at every real point allowed by this chart. -/
def rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale : CalculusRule :=
  { rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:14"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .defined (.app1 .ln (.var "d")), .nint (.var "m")] }

noncomputable def rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale.heads : List HeadSemantics := rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads

theorem rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale.heads
      rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale.heads, rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  slope_values [rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale] at hc ⊢
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hc ⊢
  obtain ⟨hn, hd, hm⟩ := hc
  have hd := exprValue_pos_of_ln_defined_real hd
  slope_values [rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting] at hd
  generalize env "d" = d, env "m" = m, env "n" = n, env "n2" = n2 at *
  subst n2
  refine ⟨d ^ m, .of_forall fun x hF => ?_⟩
  simp only [realWithHeads_pow_defined_iff, realWithHeads_pow_eq, root_two_eq_sqrt_withHeadInterpretation,
    root_two_defined_iff_nonneg_withHeadInterpretation] at hF ⊢
  have hy := RealRule.pos_of_not_int (p := m) hm (by tauto : 0 < d * x ∨ d*x ≠ 0 ∧ ∃ k : ℤ, m = k)
  have hx : 0 < x := pos_of_mul_pos_right hy hd.le
  have hR := (Real.sqrt_pos.2 (mul_pos hd hx)).ne'
  have hX := (Real.sqrt_pos.2 hx).ne'
  refine ⟨by tauto, ⟨⟨.inl hd, hx.le⟩, hy.le, ?_⟩, ?_, ?_⟩
  · assumption
  · convert (real_sqrt_scale_factors m hd hx).2 using 1
    ring_nf
  · rw [Real.mul_rpow hd.le hx.le]
    ring

end OSR.Rubi
