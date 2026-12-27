module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantExcluded
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.1.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul
        (.app2 .mul (.var "e") (.var "g")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := by linear_combination q1
  have h1 : P.powDefined (d + (e * x)) m := by grind
  have h2 : P.powDefined (f + (g * x)) m := by grind
  have e0 : ((d * f) + ((e * g) * (x) ^ 2)) =
      (d + (e * x)) * (f + (g * x)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * K) (u' := (e * 1)) (v' := (g * 1))
    (z' := ((e * g) * (2 * x ^ 1 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.heads rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := by linear_combination q1
  have h1 : (PowerExtension.realWithHeads E).powDefined (d + (e * x)) m := by grind
  have h2 : (PowerExtension.realWithHeads E).powDefined (f + (g * x)) m := by grind
  have e0 : ((d * f) + ((e * g) * (x) ^ 2)) =
      (d + (e * x)) * (f + (g * x)) := by grind
  exact powDefined_of_eq_product_real h1 h2 e0

theorem rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by slope_values [rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.heads rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.heads]) rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul
        (.app2 .mul (.var "e") (.var "g")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions F' rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := by linear_combination q1
  have h1 : P.powDefined (d + (e * x)) m := by grind
  have h2 : P.powDefined (f + (g * x)) m := by grind
  have e0 : ((d * f) + ((e * g) * (x) ^ 2)) =
      (d + (e * x)) * (f + (g * x)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * K) (u' := (e * 1)) (v' := (g * 1))
    (z' := ((e * g) * (2 * x ^ 1 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads], fun E _ => rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hx ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := by linear_combination q1
  have h1 : (PowerExtension.realWithHeads E).powDefined (d + (e * x)) m := by grind
  have h2 : (PowerExtension.realWithHeads E).powDefined (f + (g * x)) m := by grind
  have e0 : ((d * f) + ((e * g) * (x) ^ 2)) =
      (d + (e * x)) * (f + (g * x)) := by grind
  exact powDefined_of_eq_product_real h1 h2 e0

theorem rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc'
  simp only [rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by slope_values [rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads]) rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting]))

theorem rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
        (.app2 .mul (.var "c") (.var "e")) (.pow (.var "x") (.int 3)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.result rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : p = m := by linear_combination -q1
  have h1 : P.powDefined (d + (e * x)) p := by grind
  have h2 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by grind
  have e0 : ((a * d) + ((c * e) * (x) ^ 3)) =
      (d + (e * x)) * ((a + (b * x)) + (c * (x) ^ 2)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (p + -1 * K) (u' := (e * 1)) (v' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
    (z' := ((c * e) * (3 * x ^ 2 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.heads], fun E _ => rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : p = m := by linear_combination -q1
  have h1 : (PowerExtension.realWithHeads E).powDefined (d + (e * x)) p := by grind
  have h2 : (PowerExtension.realWithHeads E).powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by grind
  have e0 : ((a * d) + ((c * e) * (x) ^ 3)) =
      (d + (e * x)) * ((a + (b * x)) + (c * (x) ^ 2)) := by grind
  exact powDefined_of_eq_product_real h1 h2 e0

theorem rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.body rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by slope_values [rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.heads]) rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.var "x"))), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (c) * ((a + (b * x)) + (c * (x) ^ 2)) = (((b * (2)⁻¹) + (c * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_const_mul_square_base_pow (K := K) hj h1 hz0 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := (c * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d + (e * x))) (m)) * (P.pow ((f + (g * x))) (n)) * h5

theorem rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting.heads rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting.heads]) rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (1) * (((d + (e * x))) *
      (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * x)) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (v' := (e * 1))
      (w' := ((c * 1) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * x))) (m) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((d + (e * x))) (m)) * (P.pow ((f + (g * x))) (n)) * h5

theorem rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting.heads rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting.heads]) rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions F' rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined (a + (c * (x) ^ 2)) p := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (a + (c * (x) ^ 2)) = (1) * (((d + (e * x))) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))) :=
      by grind
  have h2 : P.powDefined (d + (e * x)) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := (c * (2 * x ^ 1 * 1))) (v' := (e * 1))
      (w' := ((c * 1) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * x))) (m) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((d + (e * x))) (m)) * (P.pow ((f + (g * x))) (n)) * h5

theorem rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc'
  simp only [rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads]) rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting]))

theorem rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "p")),
        ((.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting.conditions F' rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting.result rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" =
      n, env "p" = p at *
  have q1 := hc
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (p) (P.pow x (p)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.add L a1).congr (b := (m + p)) (by push_cast; ring)
  have dv00 : P.powDefined ((b + (c * x))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((b + (c * x))) (p) (P.pow ((b + (c * x))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (e * x) = (e) * x := by
    try simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((e * x)) (m) (P.pow ((e * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by
    try simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P (((b * x) + (c * (x) ^ 2))) (p) (P.pow (((b * x) + (c * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d4 := u10.1
  have l1 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := logarithmic_derivative_xPower_mul u1n v00n x0 (by
    try simp only [w1]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (p) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = ((b * x) + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (b + (c * x)) = v0b at *
    try simp only [w1, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (p) = y1 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (m) = yv1 at *
    try generalize P.pow u1b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting.conditions rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting.body rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting] at hc'
  simp only [rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting.heads rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting.heads]) rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewriting]))

theorem rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.app2 .add (.pow (.var "d") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.int 0))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions F' rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals :=
      by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env "m" = m, env "n" =
      n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain ⟨hz, hE⟩ := hz
  have hU : P.powDefined (d + e * x) m := by grind
  have hg : P.powDefined (g * x) n := by grind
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

theorem rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_excluded_points_are_simple_zeros {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    :
    SimpleZeros I P rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.excluded := by
  intro env hc t hF e he
  slope_values [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hc
  simp only [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, List.mem_singleton] at he
  obtain rfl := he
  refine ⟨fun v => env "d" ^ 2 + -1 * env "e" ^ 2 * v ^ 2, _, .of_forall fun v => ⟨?_, ?_⟩,
    ((hasDerivAt_pow 2 t).const_mul _).const_add _, fun h0 h1 => ?_⟩
  · slope_values [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]
  · slope_values [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]
  · have d0 : env "d" ≠ 0 := by grind
    have e0 : env "e" ≠ 0 := by grind
    have t0 : t = 0 := by simpa [e0] using h1
    simp [t0, d0] at h0

theorem rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ =>
      ⟨(rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_excluded_points_are_simple_zeros (InterpretationLaws.realWithHeads E)).excluded_point_isolated (InterpretationLaws.realWithHeads E),
    rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app2 .add (.pow (.var "d") (.int 2))
      (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2))))]
      _ fun env hc x hF hp => ?_)⟩⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hc hx ⊢
  have x0 : (∃ j : ℤ, env "n" = j) ∨ 0 < env "g" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact q1.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at h
      exact h)
  have hp := hp _ (List.mem_singleton.2 rfl)
  slope_values [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hp
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env "m" = m, env "n" =
      n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hg : (PowerExtension.realWithHeads E).powDefined (g * x) n := by grind
  refine ⟨?_, .inr ⟨hp, 0, by simp⟩⟩
  exact powDefined_of_mul_of_int_or_pos_real hg x0 rfl

theorem rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
    "x"
    rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hc'
  simp only [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_cuts_and_zeros ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads]) rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex 
    (fun E => rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_excluded_points_are_simple_zeros (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]))

end OSR.Rubi
