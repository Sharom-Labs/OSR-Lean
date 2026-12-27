module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsLocallyConstantFactorRules095To104OfXPowerByRewriting
import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsLocallyConstantFactorVersion4_16Rules020To085OfXPowerAndTwoBinomialPowersByRewriting
import OSR.Toolkit.IntegralXOrder
import OSR.Toolkit.ReductionWithSimpleZeros

@[expose] public section

/-! # Integral powers of `x`, away from the new denominator zeros -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Drop the cut of `x` at integral order `m`, retaining the denominator zeros. -/
def rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower : CalculusRule :=
  { rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower"
    conditions := .int (.var "m") :: rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower.heads : List HeadSemantics := rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower.conditions rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower.body F'
      [((.app2 .add (.pow (.var "d") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.int 0))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower.conditions F' rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower.result rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower] at hc hF hz ⊢
  slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p, env "q" = q at *
  obtain ⟨horder, q1, q2, q3, q4, q5, q6⟩ := hc
  obtain rfl := q1
  have hE := hz
  have hU : P.powDefined (d + e * P.pow x n) q := by grind
  have hg : P.powDefined (f * x) m := by grind
  have hz := (PowerEquals.of_integral_order L (right_ne_zero_of_mul (L.pow.ne_zero _ _ hg)) horder).1
  have E0 := L.pow.ne_zero _ _ hE
  have u0 := L.pow.ne_zero _ _ hU
  have dx : P.powDefined x n := by grind
  have hX := L.pow_two_mul dx
  have dxx := (L.alg.mul_int x n 2 dx).1
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at dxx
  have ew : d * (d ^ 2 + -1 * e ^ 2 * P.pow x (2 * n))⁻¹ + -1 * e * P.pow x n *
      (d ^ 2 + -1 * e ^ 2 * P.pow x (2 * n))⁻¹ = (d + e * P.pow x n)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have k := mul_inv_cancel₀ E0
    rw [hX] at k ⊢
    linear_combination k
  obtain ⟨h1, h2⟩ := J.inv _ _ hU
  have n1 := L.pow_ne hz
  have x0 := L.pow.ne_zero _ _ hz
  have g0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hg)
  rw [ew, show -1 * q = -q by ring, h2]
  refine ⟨by grind, by grind, by field_simp; ring, ?_⟩
  field_simp

theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower.heads rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_simple_zeros ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower.heads, rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.heads])
    (fun E env hc => rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros (InterpretationLaws.complexWithHeads E) env hc.2)
    fun E => rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ [] _ _ (by simp [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower, rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting]))

/-- Drop the cut of `x` at integral order `m`, retaining the denominator zeros. -/
def rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower : CalculusRule :=
  { rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower"
    conditions := .int (.var "m") :: rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower.heads : List HeadSemantics := rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower.conditions rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower.body F'
      [((.app2 .add (.pow (.var "d") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.int 0))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower.conditions F' rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower.result rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower] at hc hF hz ⊢
  slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p, env "q" = q at *
  obtain ⟨horder, q1, q2, q3, q4, q5, q6⟩ := hc
  obtain rfl := q1
  have hE := hz
  have hU : P.powDefined (d + e * P.pow x n) q := by grind
  have hg : P.powDefined (f * x) m := by grind
  have hz := (PowerEquals.of_integral_order L (right_ne_zero_of_mul (L.pow.ne_zero _ _ hg)) horder).1
  have E0 := L.pow.ne_zero _ _ hE
  have u0 := L.pow.ne_zero _ _ hU
  have dx : P.powDefined x n := by grind
  have hX := L.pow_two_mul dx
  have dxx := (L.alg.mul_int x n 2 dx).1
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at dxx
  have ew : d * (d ^ 2 + -1 * e ^ 2 * P.pow x (2 * n))⁻¹ + -1 * e * P.pow x n *
      (d ^ 2 + -1 * e ^ 2 * P.pow x (2 * n))⁻¹ = (d + e * P.pow x n)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have k := mul_inv_cancel₀ E0
    rw [hX] at k ⊢
    linear_combination k
  obtain ⟨h1, h2⟩ := J.inv _ _ hU
  have n1 := L.pow_ne hz
  have x0 := L.pow.ne_zero _ _ hz
  have g0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hg)
  rw [ew, show -1 * q = -q by ring, h2]
  refine ⟨by grind, by grind, by field_simp; ring, ?_⟩
  field_simp

theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower.heads rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_simple_zeros ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower.heads, rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.heads])
    (fun E env hc => rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros (InterpretationLaws.complexWithHeads E) env hc.2)
    fun E => rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ [] _ _ (by simp [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower, rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting]))

theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower_instance : IntegralCutPointInstance rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.offCutComplex.head! (Function.update integralXEnv "n2" 2) (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewritingIntegralXPower, rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] <;> first | exact ⟨1, by norm_num⟩ | exact ⟨⟨1, by norm_num⟩, ⟨2, by norm_num⟩⟩

theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower_instance : IntegralCutPointInstance rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.offCutComplex.head! (Function.update integralXEnv "n2" 2) (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewritingIntegralXPower, rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] <;> first | exact ⟨1, by norm_num⟩ | exact ⟨⟨1, by norm_num⟩, ⟨2, by norm_num⟩⟩

end OSR.Rubi
