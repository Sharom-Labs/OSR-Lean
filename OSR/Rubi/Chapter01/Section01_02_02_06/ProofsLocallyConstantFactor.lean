module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_06.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients

@[expose] public section

/-!
# Rubi section 1.2.2.6: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.int 2)))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.conditions F' rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.result rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : ((4 * c)) * ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = ((b + ((2 * c) * (x) ^ 2))) ^ 2 :=
      by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (w' := ((2 * c) * (2 * x ^ 1 * 1))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d * x)) (m)) * (I.ext.fn "Pq" [P.pow x 2]) * h5

theorem rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.conditions rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.body rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.heads rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting.heads]) rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_02_06Version4_16Rule004XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerRewriting]))

end OSR.Rubi
