module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LogarithmParts

@[expose] public section
noncomputable section

/-! # Removing a polynomial cut at integral order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At integral order the transformed power bases need not avoid their old cuts. -/
def rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder : CalculusRule :=
  { rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder"
    conditions := .int (.var "q") :: rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder.heads : List HeadSemantics := rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting.heads

theorem rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder.heads rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder.heads, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder] at hc hF ⊢
  slope_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "e1" = e1, env "d2" = d2,
    env "e2" = e2, env "n" = n, env "m" = m, env "q" = q at *
  obtain ⟨ho, q0, q1, q2, q3⟩ := hc
  obtain ⟨⟨⟨hm, r1⟩, r2⟩, hl⟩ := hF
  have K := L.pow
  have u0 := K.ne_zero _ _ r1
  have v0 := K.ne_zero _ _ r2
  have hz : P.powDefined (1 + e1 * e2 * (d1 * d2)⁻¹ * x ^ 2) q := by
    obtain ⟨n, rfl⟩ := ho
    apply K.int_defined
    rw [one_add_mul_sq_eq_opposite_linear_factors q0 q1 q2]
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero q1 q2)) (mul_ne_zero u0 v0)
  have w0 := K.ne_zero _ _ hz
  have hd := mul_ne_zero q1 q2
  have p0 := L.alg.ne_zero _ _ hz
  refine ⟨⟨⟨hm, hd, hz⟩, hl⟩, ⟨⟨⟨u0, r1⟩, v0, r2⟩, ⟨hd, w0⟩, hz⟩, ?_, ?_⟩
  · linear_combination -q * logDeriv_one_add_mul_sq_eq_sum_linear q0 q1 q2 u0 v0
  · generalize P.pow (1 + e1 * e2 * (d1 * d2)⁻¹ * x ^ 2) q = r at p0 ⊢
    field_simp

theorem rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder_cut1_instance :
    IntegralCutPointInstance rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting.offCutComplex[0]! (Function.update integralXEnv "e2" (-1)) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting]
  · have h : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [h] with z hz
    have h1 : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have h2 : 1 + -z ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      simp at hr
      linarith
    integral_cut_point_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting]
    all_goals simp only [h1, h2, true_and, or_true, and_true]
    have hz0 : z ≠ 0 := by intro he; simp [he] at hz; linarith
    exact ⟨⟨⟨Or.inl (Or.inl (by linarith)), Or.inl (Or.inl (by linarith))⟩, Or.inr (fun h => h)⟩, Or.inl (Or.inl (by linarith)), hz0⟩
  · integral_cut_point_values [rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder, rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewriting]

end OSR.Rubi
