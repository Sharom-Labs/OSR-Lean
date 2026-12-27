module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.4.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.conditions rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a1") (.var "a2"))
        (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n")))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.conditions F' rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.result rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "c" = c, env "d" = d,
      env "n" = n, env "non2" = non2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (n * (2)⁻¹) = non2 := q1.symm
  have hx : P.powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : P.powDefined (a1 + (b1 * P.pow (x) ((n * (2)⁻¹)))) p := by grind
  have h2 : P.powDefined (a2 + (b2 * P.pow (x) ((n * (2)⁻¹)))) p := by grind
  have e0 : ((a1 * a2) + ((b1 * b2) * P.pow (x) (n))) =
      (a1 + (b1 * P.pow (x) ((n * (2)⁻¹)))) * (a2 + (b2 * P.pow (x) ((n * (2)⁻¹)))) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (p + -1 * K) (u' := (b1 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
      (v' := (b2 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
    (z' := ((b1 * b2) * (n * P.pow x (n + -1)))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.heads rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.heads], fun E _ => rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting] at hc hx ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "c" = c, env "d" = d,
      env "n" = n, env "non2" = non2, env "p" = p, env "q" = q at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (n * (2)⁻¹) = non2 := q1.symm
  have hx : (PowerExtension.realWithHeads E).powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : (PowerExtension.realWithHeads E).powDefined (a1 + (b1 * (PowerExtension.realWithHeads E).pow (x)
      ((n * (2)⁻¹)))) p := by grind
  have h2 : (PowerExtension.realWithHeads E).powDefined (a2 + (b2 * (PowerExtension.realWithHeads E).pow (x)
      ((n * (2)⁻¹)))) p := by grind
  have e0 : ((a1 * a2) + ((b1 * b2) * (PowerExtension.realWithHeads E).pow (x) (n))) =
      (a1 + (b1 * (PowerExtension.realWithHeads E).pow (x) ((n * (2)⁻¹)))) *
        (a2 + (b2 * (PowerExtension.realWithHeads E).pow (x) ((n * (2)⁻¹)))) := by grind
  exact powDefined_of_eq_product_real h1 h2 e0

theorem rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.conditions rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.body rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting] at hc'
  simp only [rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting] at hv ⊢
      have h1 : (PowerExtension.complexWithHeads E).powDefined v (env "n" * 2⁻¹) := by grind
      have h2 := (InterpretationLaws.complexWithHeads E).powDefined_two_mul h1
      rwa [show 2 * (env "n" * 2⁻¹) = env "n" by ring] at h2)

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.heads rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting.heads]) rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_01Rule044FunctionTimesThreeBinomialPowersRewriting]))

theorem rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a1") (.var "a2"))
        (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.var "n")))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions F' rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.result rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n, env "n2" = n2, env "non2" = non2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (n * (2)⁻¹) = non2 := q1.symm
  obtain rfl : (2 * n) = n2 := q2.symm
  have hx : P.powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : P.powDefined (a1 + (b1 * P.pow (x) ((n * (2)⁻¹)))) p := by grind
  have h2 : P.powDefined (a2 + (b2 * P.pow (x) ((n * (2)⁻¹)))) p := by grind
  have e0 : ((a1 * a2) + ((b1 * b2) * P.pow (x) (n))) =
      (a1 + (b1 * P.pow (x) ((n * (2)⁻¹)))) * (a2 + (b2 * P.pow (x) ((n * (2)⁻¹)))) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (p + -1 * K) (u' := (b1 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
      (v' := (b2 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
    (z' := ((b1 * b2) * (n * P.pow x (n + -1)))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.heads rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting] at hc hx ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n, env "n2" = n2, env "non2" = non2, env "p" = p, env "q" = q at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (n * (2)⁻¹) = non2 := q1.symm
  obtain rfl : (2 * n) = n2 := q2.symm
  have hx : (PowerExtension.realWithHeads E).powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : (PowerExtension.realWithHeads E).powDefined (a1 + (b1 * (PowerExtension.realWithHeads E).pow (x)
      ((n * (2)⁻¹)))) p := by grind
  have h2 : (PowerExtension.realWithHeads E).powDefined (a2 + (b2 * (PowerExtension.realWithHeads E).pow (x)
      ((n * (2)⁻¹)))) p := by grind
  have e0 : ((a1 * a2) + ((b1 * b2) * (PowerExtension.realWithHeads E).pow (x) (n))) =
      (a1 + (b1 * (PowerExtension.realWithHeads E).pow (x) ((n * (2)⁻¹)))) *
        (a2 + (b2 * (PowerExtension.realWithHeads E).pow (x) ((n * (2)⁻¹)))) := by grind
  exact powDefined_of_eq_product_real h1 h2 e0

theorem rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.body rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting] at hv ⊢
      have h1 : (PowerExtension.complexWithHeads E).powDefined v (env "n" * 2⁻¹) := by grind
      have h2 := (InterpretationLaws.complexWithHeads E).powDefined_two_mul h1
      rwa [show 2 * (env "n" * 2⁻¹) = env "n" by ring] at h2)

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.heads rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting.heads]) rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_01Rule045FunctionTimesTwoBinomialPowersTimesTrinomialPowerRewriting]))

theorem rubi01_04_01Rule047FourBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_01Rule047FourBinomialPowersRewriting.conditions rubi01_04_01Rule047FourBinomialPowersRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "e1") (.var "e2"))
        (.app2 .mul (.app2 .mul (.var "f1") (.var "f2")) (.pow (.var "x") (.var "n")))),
        (.var "r"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule047FourBinomialPowersRewriting.conditions F' rubi01_04_01Rule047FourBinomialPowersRewriting.result rubi01_04_01Rule047FourBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_04_01Rule047FourBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e1" = e1, env "e2" = e2, env
      "f1" = f1, env "f2" = f2, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q, env "r" = r at
      *
  generalize I.ext.fn "k" [r] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (n * (2)⁻¹) = n2 := q1.symm
  have hx : P.powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : P.powDefined (e1 + (f1 * P.pow (x) ((n * (2)⁻¹)))) r := by grind
  have h2 : P.powDefined (e2 + (f2 * P.pow (x) ((n * (2)⁻¹)))) r := by grind
  have e0 : ((e1 * e2) + ((f1 * f2) * P.pow (x) (n))) =
      (e1 + (f1 * P.pow (x) ((n * (2)⁻¹)))) * (e2 + (f2 * P.pow (x) ((n * (2)⁻¹)))) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (r + -1 * K) (u' := (f1 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
      (v' := (f2 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
    (z' := ((f1 * f2) * (n * P.pow x (n + -1)))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_04_01Rule047FourBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule047FourBinomialPowersRewriting.heads rubi01_04_01Rule047FourBinomialPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule047FourBinomialPowersRewriting.heads], fun E _ => rubi01_04_01Rule047FourBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_04_01Rule047FourBinomialPowersRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e1" = e1, env "e2" = e2, env
      "f1" = f1, env "f2" = f2, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q, env "r" = r at
      *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (n * (2)⁻¹) = n2 := q1.symm
  have hx : (PowerExtension.realWithHeads E).powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : (PowerExtension.realWithHeads E).powDefined (e1 + (f1 * (PowerExtension.realWithHeads E).pow (x)
      ((n * (2)⁻¹)))) r := by grind
  have h2 : (PowerExtension.realWithHeads E).powDefined (e2 + (f2 * (PowerExtension.realWithHeads E).pow (x)
      ((n * (2)⁻¹)))) r := by grind
  have e0 : ((e1 * e2) + ((f1 * f2) * (PowerExtension.realWithHeads E).pow (x) (n))) =
      (e1 + (f1 * (PowerExtension.realWithHeads E).pow (x) ((n * (2)⁻¹)))) *
        (e2 + (f2 * (PowerExtension.realWithHeads E).pow (x) ((n * (2)⁻¹)))) := by grind
  exact powDefined_of_eq_product_real h1 h2 e0

theorem rubi01_04_01Rule047FourBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_04_01Rule047FourBinomialPowersRewriting.conditions rubi01_04_01Rule047FourBinomialPowersRewriting.body rubi01_04_01Rule047FourBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_04_01Rule047FourBinomialPowersRewriting] at hc'
  simp only [rubi01_04_01Rule047FourBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule047FourBinomialPowersRewriting] at hv ⊢
      have h1 : (PowerExtension.complexWithHeads E).powDefined v (env "n" * 2⁻¹) := by grind
      have h2 := (InterpretationLaws.complexWithHeads E).powDefined_two_mul h1
      rwa [show 2 * (env "n" * 2⁻¹) = env "n" by ring] at h2)

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_04_01Rule047FourBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule047FourBinomialPowersRewriting.heads rubi01_04_01Rule047FourBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule047FourBinomialPowersRewriting.heads]) rubi01_04_01Rule047FourBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_04_01Rule047FourBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_01Rule047FourBinomialPowersRewriting]))

/-- A power of a constant sum over the power of a proportional one: every power of `c + d v` has a
value where the one with the exponent `n` has it. -/
theorem rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting.conditions rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting.body rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting.result rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "v" = v, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨-, hn⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.pow_of_nonint _ _ m hn h2
  have p1 := L.alg.add (c + d * v) m n h3 h2
  have h4 := L.pow_ne h3
  refine ⟨p1.1, ⟨h1, h3, h4⟩, ?_⟩
  rw [p1.2]
  generalize P.pow (a + b * v) m = X
  generalize P.pow (c + d * v) m = Y at *
  generalize P.pow (c + d * v) n = Z
  field_simp

theorem rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_real : rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting.HoldsForAllExponents .real := rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_of_laws PolynomialLawsNearPoint.real

theorem rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_off_all_cuts : rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting.HoldsOffAllCuts .complex := rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewriting_holds_of_laws PolynomialLawsNearPoint.complex

theorem rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.conditions rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))),
        (.app2 .mul (.var "p") (.var "q"))), ((.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))), (.app2 .mul (.var "p") (.var "r")))])
        :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.conditions F' rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.result rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" =
      p, env "q" = q, env "r" = r, env "u" = u at *
  obtain ⟨q1, q2, q3⟩ := hc
  have d0 : P.powDefined (x) (n) := by grind
  have n0 := L.pow.ne_zero _ _ d0
  have y0 := (PowerEquals.self d0).ne_zero L
  have s0 := L.pow_sub_one (p := n) n0
  have d1 : P.powDefined ((a + (b * P.pow (x) (n)))) (q) := by grind
  have n1 := L.pow.ne_zero _ _ d1
  have y1 := (PowerEquals.self d1).ne_zero L
  have s1 := L.pow_sub_one (p := q) n1
  have d2 : P.powDefined ((c + (d * P.pow (x) (n)))) (r) := by grind
  have n2 := L.pow.ne_zero _ _ d2
  have y2 := (PowerEquals.self d2).ne_zero L
  have s2 := L.pow_sub_one (p := r) n2
  have d3 : P.powDefined (((e * P.pow ((a + (b * P.pow (x) (n)))) (q)) * P.pow
      ((c + (d * P.pow (x) (n)))) (r))) (p) := by grind
  have n3 := L.pow.ne_zero _ _ d3
  have k3 : e ≠ 0 := fun h => n3 (by rw [h]; simp)
  have y3 := (PowerEquals.self d3).ne_zero L
  have s3 := L.pow_sub_one (p := p) n3
  have d4 : P.powDefined ((a + (b * P.pow (x) (n)))) ((p * q)) := by grind
  have y4 := (PowerEquals.self d4).ne_zero L
  have d5 : P.powDefined ((c + (d * P.pow (x) (n)))) ((p * r)) := by grind
  have y5 := (PowerEquals.self d5).ne_zero L
  refine ⟨by grind, by grind, ?_, ?_⟩
  · try simp only [s0, s1, s2, s3]
    try generalize P.pow ((c + (d * P.pow (x) (n)))) ((p * r)) = g5 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) ((p * q)) = g4 at *
    try generalize P.pow (((e * P.pow ((a + (b * P.pow (x) (n)))) (q)) * P.pow
      ((c + (d * P.pow (x) (n)))) (r))) (p) = g3 at *
    try generalize P.pow ((c + (d * P.pow (x) (n)))) (r) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (q) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)
  · try generalize P.pow ((c + (d * P.pow (x) (n)))) ((p * r)) = g5 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) ((p * q)) = g4 at *
    try generalize P.pow (((e * P.pow ((a + (b * P.pow (x) (n)))) (q)) * P.pow
      ((c + (d * P.pow (x) (n)))) (r))) (p) = g3 at *
    try generalize P.pow ((c + (d * P.pow (x) (n)))) (r) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (q) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.conditions rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.body rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v => by
      slope_values [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.heads rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.heads]) rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting]))

theorem rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting.heads rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_off_all_cuts

theorem rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.conditions rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))),
        (.app2 .mul (.var "p") (.var "r"))), ((.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))), (.app2 .mul (.var "q") (.var "s")))])
        :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.conditions F' rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.result rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" =
      n, env "p" = p, env "q" = q, env "r" = r, env "s" = s, env "u" = u at *
  obtain ⟨q1, q2, q3⟩ := hc
  have d0 : P.powDefined (x) (n) := by grind
  have n0 := L.pow.ne_zero _ _ d0
  have y0 := (PowerEquals.self d0).ne_zero L
  have s0 := L.pow_sub_one (p := n) n0
  have d1 : P.powDefined ((a + (b * P.pow (x) (n)))) (r) := by grind
  have n1 := L.pow.ne_zero _ _ d1
  have y1 := (PowerEquals.self d1).ne_zero L
  have s1 := L.pow_sub_one (p := r) n1
  have d2 : P.powDefined ((e * P.pow ((a + (b * P.pow (x) (n)))) (r))) (p) := by grind
  have n2 := L.pow.ne_zero _ _ d2
  have k2 : e ≠ 0 := fun h => n2 (by rw [h]; simp)
  have y2 := (PowerEquals.self d2).ne_zero L
  have s2 := L.pow_sub_one (p := p) n2
  have d3 : P.powDefined ((c + (d * P.pow (x) (n)))) (s) := by grind
  have n3 := L.pow.ne_zero _ _ d3
  have y3 := (PowerEquals.self d3).ne_zero L
  have s3 := L.pow_sub_one (p := s) n3
  have d4 : P.powDefined ((f * P.pow ((c + (d * P.pow (x) (n)))) (s))) (q) := by grind
  have n4 := L.pow.ne_zero _ _ d4
  have k4 : f ≠ 0 := fun h => n4 (by rw [h]; simp)
  have y4 := (PowerEquals.self d4).ne_zero L
  have s4 := L.pow_sub_one (p := q) n4
  have d5 : P.powDefined ((a + (b * P.pow (x) (n)))) ((p * r)) := by grind
  have y5 := (PowerEquals.self d5).ne_zero L
  have d6 : P.powDefined ((c + (d * P.pow (x) (n)))) ((q * s)) := by grind
  have y6 := (PowerEquals.self d6).ne_zero L
  refine ⟨by grind, by grind, ?_, ?_⟩
  · try simp only [s0, s1, s2, s3, s4]
    try generalize P.pow ((c + (d * P.pow (x) (n)))) ((q * s)) = g6 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) ((p * r)) = g5 at *
    try generalize P.pow ((f * P.pow ((c + (d * P.pow (x) (n)))) (s))) (q) = g4 at *
    try generalize P.pow ((c + (d * P.pow (x) (n)))) (s) = g3 at *
    try generalize P.pow ((e * P.pow ((a + (b * P.pow (x) (n)))) (r))) (p) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (r) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)
  · try generalize P.pow ((c + (d * P.pow (x) (n)))) ((q * s)) = g6 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) ((p * r)) = g5 at *
    try generalize P.pow ((f * P.pow ((c + (d * P.pow (x) (n)))) (s))) (q) = g4 at *
    try generalize P.pow ((c + (d * P.pow (x) (n)))) (s) = g3 at *
    try generalize P.pow ((e * P.pow ((a + (b * P.pow (x) (n)))) (r))) (p) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (r) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.conditions rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.body rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v => by
      slope_values [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.heads rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.heads]) rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting]))

theorem rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting.heads rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts

theorem rubi01_04_01Rule048FunctionTimesLinearPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_01Rule048FunctionTimesLinearPowerRewriting.conditions rubi01_04_01Rule048FunctionTimesLinearPowerRewriting.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))),
        (.app2 .mul (.var "p") (.var "q")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule048FunctionTimesLinearPowerRewriting.conditions F' rubi01_04_01Rule048FunctionTimesLinearPowerRewriting.result
      rubi01_04_01Rule048FunctionTimesLinearPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_04_01Rule048FunctionTimesLinearPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q, env "u" =
      u at *
  have q1 := hc
  have d0 : P.powDefined ((d * (a + (b * x)))) (q) := by grind
  have n0 := L.pow.ne_zero _ _ d0
  have k0 : d ≠ 0 := fun h => n0 (by rw [h]; simp)
  have y0 := (PowerEquals.self d0).ne_zero L
  have s0 := L.pow_sub_one (p := q) n0
  have d1 : P.powDefined ((c * P.pow ((d * (a + (b * x)))) (q))) (p) := by grind
  have n1 := L.pow.ne_zero _ _ d1
  have k1 : c ≠ 0 := fun h => n1 (by rw [h]; simp)
  have y1 := (PowerEquals.self d1).ne_zero L
  have s1 := L.pow_sub_one (p := p) n1
  have d2 : P.powDefined ((a + (b * x))) ((p * q)) := by grind
  have n2 := L.pow.ne_zero _ _ d2
  have y2 := (PowerEquals.self d2).ne_zero L
  refine ⟨by grind, by grind, ?_, ?_⟩
  · try simp only [s0, s1]
    try generalize P.pow ((a + (b * x))) ((p * q)) = g2 at *
    try generalize P.pow ((c * P.pow ((d * (a + (b * x)))) (q))) (p) = g1 at *
    try generalize P.pow ((d * (a + (b * x)))) (q) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)
  · try generalize P.pow ((a + (b * x))) ((p * q)) = g2 at *
    try generalize P.pow ((c * P.pow ((d * (a + (b * x)))) (q))) (p) = g1 at *
    try generalize P.pow ((d * (a + (b * x)))) (q) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_04_01Rule048FunctionTimesLinearPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x"
    rubi01_04_01Rule048FunctionTimesLinearPowerRewriting.conditions rubi01_04_01Rule048FunctionTimesLinearPowerRewriting.body rubi01_04_01Rule048FunctionTimesLinearPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_04_01Rule048FunctionTimesLinearPowerRewriting] at hc'
  simp only [rubi01_04_01Rule048FunctionTimesLinearPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule048FunctionTimesLinearPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v =>
        by
      slope_values [rubi01_04_01Rule048FunctionTimesLinearPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_04_01Rule048FunctionTimesLinearPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_04_01Rule048FunctionTimesLinearPowerRewriting.heads
    rubi01_04_01Rule048FunctionTimesLinearPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule048FunctionTimesLinearPowerRewriting.heads])
      rubi01_04_01Rule048FunctionTimesLinearPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_04_01Rule048FunctionTimesLinearPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_01Rule048FunctionTimesLinearPowerRewriting]))

theorem rubi01_04_01Rule048FunctionTimesLinearPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule048FunctionTimesLinearPowerRewriting.heads
    rubi01_04_01Rule048FunctionTimesLinearPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule048FunctionTimesLinearPowerRewriting_holds_off_all_cuts

theorem rubi01_04_01Rule049FunctionTimesLinearPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_01Rule049FunctionTimesLinearPowerRewriting.conditions rubi01_04_01Rule049FunctionTimesLinearPowerRewriting.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))),
        (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.var "q")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule049FunctionTimesLinearPowerRewriting.conditions F' rubi01_04_01Rule049FunctionTimesLinearPowerRewriting.result
      rubi01_04_01Rule049FunctionTimesLinearPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_04_01Rule049FunctionTimesLinearPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" =
      q, env "u" = u at *
  have q1 := hc
  have d0 : P.powDefined ((a + (b * x))) (n) := by grind
  have n0 := L.pow.ne_zero _ _ d0
  have y0 := (PowerEquals.self d0).ne_zero L
  have s0 := L.pow_sub_one (p := n) n0
  have d1 : P.powDefined ((d * P.pow ((a + (b * x))) (n))) (q) := by grind
  have n1 := L.pow.ne_zero _ _ d1
  have k1 : d ≠ 0 := fun h => n1 (by rw [h]; simp)
  have y1 := (PowerEquals.self d1).ne_zero L
  have s1 := L.pow_sub_one (p := q) n1
  have d2 : P.powDefined ((c * P.pow ((d * P.pow ((a + (b * x))) (n))) (q))) (p) := by grind
  have n2 := L.pow.ne_zero _ _ d2
  have k2 : c ≠ 0 := fun h => n2 (by rw [h]; simp)
  have y2 := (PowerEquals.self d2).ne_zero L
  have s2 := L.pow_sub_one (p := p) n2
  have d3 : P.powDefined ((a + (b * x))) (((n * p) * q)) := by grind
  have y3 := (PowerEquals.self d3).ne_zero L
  refine ⟨by grind, by grind, ?_, ?_⟩
  · try simp only [s0, s1, s2]
    try generalize P.pow ((a + (b * x))) (((n * p) * q)) = g3 at *
    try generalize P.pow ((c * P.pow ((d * P.pow ((a + (b * x))) (n))) (q))) (p) = g2 at *
    try generalize P.pow ((d * P.pow ((a + (b * x))) (n))) (q) = g1 at *
    try generalize P.pow ((a + (b * x))) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)
  · try generalize P.pow ((a + (b * x))) (((n * p) * q)) = g3 at *
    try generalize P.pow ((c * P.pow ((d * P.pow ((a + (b * x))) (n))) (q))) (p) = g2 at *
    try generalize P.pow ((d * P.pow ((a + (b * x))) (n))) (q) = g1 at *
    try generalize P.pow ((a + (b * x))) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_04_01Rule049FunctionTimesLinearPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x"
    rubi01_04_01Rule049FunctionTimesLinearPowerRewriting.conditions rubi01_04_01Rule049FunctionTimesLinearPowerRewriting.body rubi01_04_01Rule049FunctionTimesLinearPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_04_01Rule049FunctionTimesLinearPowerRewriting] at hc'
  simp only [rubi01_04_01Rule049FunctionTimesLinearPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule049FunctionTimesLinearPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v =>
        by
      slope_values [rubi01_04_01Rule049FunctionTimesLinearPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_04_01Rule049FunctionTimesLinearPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_04_01Rule049FunctionTimesLinearPowerRewriting.heads
    rubi01_04_01Rule049FunctionTimesLinearPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule049FunctionTimesLinearPowerRewriting.heads])
      rubi01_04_01Rule049FunctionTimesLinearPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_04_01Rule049FunctionTimesLinearPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_01Rule049FunctionTimesLinearPowerRewriting]))

theorem rubi01_04_01Rule049FunctionTimesLinearPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule049FunctionTimesLinearPowerRewriting.heads
    rubi01_04_01Rule049FunctionTimesLinearPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule049FunctionTimesLinearPowerRewriting_holds_off_all_cuts

theorem rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting.conditions rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))),
        (.app2 .mul (.var "p") (.var "q")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting.conditions F' rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting.result
      rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q, env "u" =
      u at *
  obtain ⟨q1, q2⟩ := hc
  have d0 : P.powDefined (x) (n) := by grind
  have n0 := L.pow.ne_zero _ _ d0
  have y0 := (PowerEquals.self d0).ne_zero L
  have s0 := L.pow_sub_one (p := n) n0
  have d1 : P.powDefined ((a + (b * P.pow (x) (n)))) (q) := by grind
  have n1 := L.pow.ne_zero _ _ d1
  have y1 := (PowerEquals.self d1).ne_zero L
  have s1 := L.pow_sub_one (p := q) n1
  have d2 : P.powDefined ((c * P.pow ((a + (b * P.pow (x) (n)))) (q))) (p) := by grind
  have n2 := L.pow.ne_zero _ _ d2
  have k2 : c ≠ 0 := fun h => n2 (by rw [h]; simp)
  have y2 := (PowerEquals.self d2).ne_zero L
  have s2 := L.pow_sub_one (p := p) n2
  have d3 : P.powDefined ((a + (b * P.pow (x) (n)))) ((p * q)) := by grind
  have y3 := (PowerEquals.self d3).ne_zero L
  refine ⟨by grind, by grind, ?_, ?_⟩
  · try simp only [s0, s1, s2]
    try generalize P.pow ((a + (b * P.pow (x) (n)))) ((p * q)) = g3 at *
    try generalize P.pow ((c * P.pow ((a + (b * P.pow (x) (n)))) (q))) (p) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (q) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)
  · try generalize P.pow ((a + (b * P.pow (x) (n)))) ((p * q)) = g3 at *
    try generalize P.pow ((c * P.pow ((a + (b * P.pow (x) (n)))) (q))) (p) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (q) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x"
    rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting.conditions rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting.body rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting] at hc'
  simp only [rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting] at hv
      grind)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting.heads
    rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting.heads])
      rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting]))

theorem rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting.heads
    rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule050FunctionTimesBinomialPowerRewriting_holds_off_all_cuts

theorem rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting.conditions rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
        (.pow (.var "a") (.int (-1))))), (.app2 .mul (.var "p") (.var "q")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting.conditions F' rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting.result
      rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q, env "u" =
      u at *
  obtain ⟨q1, q2, q3⟩ := hc
  have d0 : P.powDefined (x) (n) := by grind
  have n0 := L.pow.ne_zero _ _ d0
  have y0 := (PowerEquals.self d0).ne_zero L
  have s0 := L.pow_sub_one (p := n) n0
  have d1 : P.powDefined ((a + (b * P.pow (x) (n)))) (q) := by grind
  have n1 := L.pow.ne_zero _ _ d1
  have y1 := (PowerEquals.self d1).ne_zero L
  have s1 := L.pow_sub_one (p := q) n1
  have d2 : P.powDefined ((c * P.pow ((a + (b * P.pow (x) (n)))) (q))) (p) := by grind
  have n2 := L.pow.ne_zero _ _ d2
  have k2 : c ≠ 0 := fun h => n2 (by rw [h]; simp)
  have y2 := (PowerEquals.self d2).ne_zero L
  have s2 := L.pow_sub_one (p := p) n2
  have d3 : P.powDefined ((1 + ((b * P.pow (x) (n)) * (a)⁻¹))) ((p * q)) := by grind
  have n3 := L.pow.ne_zero _ _ d3
  have y3 := (PowerEquals.self d3).ne_zero L
  refine ⟨by grind, by grind, ?_, ?_⟩
  · try simp only [s0, s1, s2]
    try generalize P.pow ((1 + ((b * P.pow (x) (n)) * (a)⁻¹))) ((p * q)) = g3 at *
    try generalize P.pow ((c * P.pow ((a + (b * P.pow (x) (n)))) (q))) (p) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (q) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)
  · try generalize P.pow ((1 + ((b * P.pow (x) (n)) * (a)⁻¹))) ((p * q)) = g3 at *
    try generalize P.pow ((c * P.pow ((a + (b * P.pow (x) (n)))) (q))) (p) = g2 at *
    try generalize P.pow ((a + (b * P.pow (x) (n)))) (q) = g1 at *
    try generalize P.pow (x) (n) = g0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x"
    rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting.conditions rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting.body rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting] at hc'
  simp only [rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting] at hv
      grind)).const_mul (c := (env "b") * ((env "a"))⁻¹) (by grind)).const_add (1)).congr fun v =>
        by
      slope_values [rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting.heads
    rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting.heads])
      rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting]))

theorem rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting.heads
    rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule051FunctionTimesBinomialPowerRewriting_holds_off_all_cuts

theorem rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting.conditions rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.pow (.var "x") (.var "n")))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting.conditions F' rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting.result rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "j" = j, env "m" = m, env "n" =
      n, env "p" = p, env "u" = u at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  obtain rfl := q1
  obtain ⟨hD, hx, hQ⟩ := hF
  obtain ⟨dx, hD⟩ := hD
  obtain rfl : p = -m := by linear_combination q2
  obtain ⟨c0, k0⟩ := q6
  have hX := (L.alg.mul_int x n 2 dx).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at hX
  have sc : c + d * P.pow x (2 * n) =
      (-1 * b ^ 2 * d⁻¹)⁻¹ * ((a + b * P.pow x n) * (a + -1 * b * P.pow x n)) := by
    rw [hX]
    field_simp
    first
      | linear_combination q3
      | linear_combination -q3
  have hk : (∃ j : ℤ, m = j) ∨ I.lt 0 (-1 * b ^ 2 * d⁻¹) := q5.imp id And.right
  have hK : P.powDefined (-1 * b ^ 2 * d⁻¹) m := by
    rcases hk with ⟨j, rfl⟩ | h
    · exact L.pow.int_defined _ j k0
    · exact J.pos _ _ h
  have hD2 := L.pow_neg_defined hD
  obtain ⟨-, sg⟩ := L.take_conjugates J (z := b * P.pow x n)
    (q4.imp (fun ⟨j, hj⟩ => ⟨-j, by rw [hj]; push_cast; rfl⟩) id) rfl (by ring) (by
      rcases hk with ⟨j, hj⟩ | h
      · exact .inl ⟨-j, by rw [hj]; push_cast; rfl⟩
      · exact .inr (J.pos_inv _ h)) sc hQ hD2 hz
  try rw [show (-1 : 𝕜) * m = -m by ring]
  refine ⟨⟨dx, hz⟩, by grind, ?_⟩
  rw [sg, (J.inv _ _ hK).2, L.pow_neg hD]
  have n1 := L.pow_ne hD
  field_simp

theorem rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting.heads rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting.heads], fun E _ => rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
      (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "j" = j, env "m" = m, env "n" =
      n, env "p" = p, env "u" = u at *
  obtain ⟨q1, q3, q2, q4, q5, q6, q7, q8⟩ := hc
  obtain rfl := q1
  obtain ⟨⟨dx, hD⟩, -, hQ⟩ := hx
  obtain rfl : p = -m := by linear_combination q3
  obtain ⟨c0, k0⟩ := q6
  have hX := ((InterpretationLaws.realWithHeads E).alg.mul_int x n 2 dx).2
  rw [show n * ((2 : ℤ) : ℝ) = 2 * n by push_cast; ring] at hX
  have sc : (-1 * b ^ 2 * d⁻¹) * (c + d * (PowerExtension.realWithHeads E).pow x (2 * n)) =
      (a + b * (PowerExtension.realWithHeads E).pow x n) * (a + -1 * b * (PowerExtension.realWithHeads E).pow x n) := by
    rw [hX]
    field_simp
    first
      | linear_combination q2
      | linear_combination -q2
  have hz : ∀ j : ℤ, m = j → (PowerExtension.realWithHeads E).powDefined
      (a + -1 * b * (PowerExtension.realWithHeads E).pow x n) (-m) := fun j hj =>
    .inr ⟨right_ne_zero_of_mul (sc ▸ mul_ne_zero k0 ((InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hQ)), -j, by
      rw [hj]; push_cast; rfl⟩
  rcases hD with h1 | ⟨-, j, hj⟩
  · rcases hQ with h2 | ⟨-, j, hj⟩
    · rcases q5 with ⟨j, hj⟩ | h3
      · exact hz j hj
      · have h4 := mul_pos (show 0 < -1 * b ^ 2 * d⁻¹ from h3.2) h2
        rw [sc] at h4
        exact .inl ((mul_pos_iff_of_pos_left h1).1 h4)
    · exact hz (-j) (by push_cast; linear_combination -hj)
  · exact hz j hj

theorem rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting.conditions rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting.body rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := ((-1) * (env "b"))) (by grind)).const_add ((env "a"))).congr fun v =>
        by
      slope_values [rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting.heads rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting.heads]) rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting]))

theorem rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting.heads rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule018FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts

end OSR.Rubi
