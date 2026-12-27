module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsLocallyConstantFactor
import OSR.Toolkit.IntegralXOrder
import OSR.Toolkit.ReductionWithSimpleZeros

@[expose] public section

/-! # Integral powers of `x`, away from the new denominator zeros -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Drop the cut of `x` at integral order `n`, retaining the denominator zeros. -/
def rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower"
    conditions := .int (.var "n") :: rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower.heads : List HeadSemantics := rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower.conditions rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower.body F'
      [((.app2 .add (.pow (.var "d") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.int 0))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower.conditions F' rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower.result rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower.integrals :=
      by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower] at hc hF hz ⊢
  slope_values [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env "m" = m, env "n" =
      n, env "p" = p at *
  obtain ⟨horder, q1, q2, q3, q4⟩ := hc
  have hE := hz
  have hU : P.powDefined (d + e * x) m := by grind
  have hg : P.powDefined (g * x) n := by grind
  have hz := (PowerEquals.of_integral_order L (right_ne_zero_of_mul (L.pow.ne_zero _ _ hg)) horder).1
  have E0 := L.pow.ne_zero _ _ hE
  have u0 := L.pow.ne_zero _ _ hU
  have ew : d * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ + -1 * e * x * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ =
      (d + e * x)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have k := mul_inv_cancel₀ E0
    linear_combination k
  obtain ⟨h1, h2⟩ := J.inv _ _ hU
  have n1 := L.pow_ne hz
  have x0 := L.pow.ne_zero _ _ hz
  have g0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hg)
  rw [ew, show -1 * m = -m by ring, h2]
  refine ⟨by grind, by grind, by field_simp; ring, ?_⟩
  field_simp

theorem rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower.heads rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_simple_zeros ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower.heads, rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads])
    (fun E env hc => rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_excluded_points_are_simple_zeros (InterpretationLaws.complexWithHeads E) env hc.2)
    fun E => rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ [] _ _ (by simp [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower, rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]))

theorem rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower_instance : IntegralCutPointInstance rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex.head! integralXEnv (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralXPower, rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] <;> first | exact ⟨1, by norm_num⟩ | exact ⟨⟨1, by norm_num⟩, ⟨2, by norm_num⟩⟩

end OSR.Rubi
