module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Proportional quadratic powers with a common factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter

/-- Only the proportionality of the quadratics is needed. The untouched power
of the linear-plus-root factor imposes no coefficient equation. -/
def rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers : CalculusRule :=
  { rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting with
    id := "integration.rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers"
    result := .app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m"))
      (.pow (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "m")) (.int (-1)))) (.var "I1")
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "c") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.int 0),
      .ne (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.int 0)]
    description := "Rewriting proportional quadratic powers" }

def rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.heads : List HeadSemantics := []

private theorem rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.conditions rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.body F'
      [((.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.conditions F' rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.result
      rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers, rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hc hF ⊢
  slope_values [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "i" = i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (i * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : i ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((g + (h * x)) + (i * (x) ^ 2)) = (i * (c)⁻¹) * (((a + (b * x)) + (c * (x) ^ 2))) := by
    grind
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((g + (h * x)) + (i * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have l := logarithmic_derivative_eq_of_proportional (u' := ((h * 1) + (i * (2 * x ^ 1 * 1))))
      (v' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) u0 v0 e0 (by
    grind)
  have hd := hF.1
  have hv := L.alg.ne_zero _ _ hz0
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination m * l
  · generalize P.pow (a + b * x + c * x ^ 2) m = z at *
    field_simp


private theorem rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers_cuts (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x"
    rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.conditions rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.body rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.offCutComplex :=
      by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  simp only [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers, rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hc hc' he
  slope_values [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hc'
  simp only [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hv ⊢,
      (hasNonzeroDerivativeNear_trinomial ((env "a")) (b := (env "b")) (c := (env "c")) (by
      slope_values [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hc
      grind) t).congr fun v => by
      slope_values [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting]⟩

theorem rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.heads
    rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.heads])
      rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers_cuts (.inl rfl)
    fun E => rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers, rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting]))

theorem rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.heads
    rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers .complex := .of_off_all_cuts (by decide) rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers_holds_off_all_cuts

theorem rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.heads rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.heads], fun E _ =>
    rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers_holds_of_laws (InterpretationLaws.realWithHeads E)
      (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF _ => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers, rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hc hx
  slope_values [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "g" = g, env "h" = h, env "i" = i at *
  have he : g + h * x + i * x ^ 2 = i * c⁻¹ * (a + b * x + c * x ^ 2) := by grind
  apply L.powDefined_of_pos
  have hne : a + b * x + c * x ^ 2 ≠ 0 := by
    intro h
    exact L.pow.ne_zero _ _ hx.1 (by rw [he, h, mul_zero])
  have hn : 0 ≤ a + b * x + c * x ^ 2 := by
    simpa [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] using hx.2.1
  exact lt_of_le_of_ne hn (Ne.symm hne)

/-- Only the proportionality of the quadratics is needed. The untouched power
of the linear-plus-root factor imposes no coefficient equation. -/
def rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers : CalculusRule :=
  { rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting with
    id := "integration.rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers"
    result := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m"))
      (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "m")) (.int (-1)))) (.var "I1")
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0),
      .ne (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.int 0)]
    description := "Rewriting proportional quadratic powers" }

def rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.heads : List HeadSemantics := []

private theorem rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.conditions rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.conditions F' rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.result
      rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers, rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hc hF ⊢
  slope_values [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "i" =
      i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : (i * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : i ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (g + (i * (x) ^ 2)) = (i * (c)⁻¹) * ((a + (c * (x) ^ 2))) := by
    grind
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (g + (i * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have l := logarithmic_derivative_eq_of_proportional (u' := (i * (2 * x ^ 1 * 1))) (v' := (c * (2 * x ^ 1 * 1))) u0 v0 e0 (by
    grind)
  have hd := hF.1
  have hv := L.alg.ne_zero _ _ hz0
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination m * l
  · generalize P.pow (a + c * x ^ 2) m = z at *
    field_simp


private theorem rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers_cuts (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x"
    rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.conditions rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.body rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.offCutComplex :=
      by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  simp only [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers, rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hc hc' he
  slope_values [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hc'
  simp only [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hv ⊢,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c")) (by
      slope_values [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hc
      grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting]⟩

theorem rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.heads
    rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.heads])
      rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers_cuts (.inl rfl)
    fun E => rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers, rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting]))

theorem rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.heads
    rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers .complex := .of_off_all_cuts (by decide) rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers_holds_off_all_cuts

theorem rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.heads rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.heads], fun E _ =>
    rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers_holds_of_laws (InterpretationLaws.realWithHeads E)
      (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF _ => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers, rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hc hx
  slope_values [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting] at hc hx ⊢
  generalize env "a" = a, env "c" = c, env "g" = g, env "i" = i at *
  have he : g + i * x ^ 2 = i * c⁻¹ * (a + c * x ^ 2) := by grind
  apply L.powDefined_of_pos
  have hne : a + c * x ^ 2 ≠ 0 := by
    intro h
    exact L.pow.ne_zero _ _ hx.1 (by rw [he, h, mul_zero])
  have hn : 0 ≤ a + c * x ^ 2 := by
    simpa [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] using hx.2.1
  exact lt_of_le_of_ne hn (Ne.symm hne)

/-- Only the proportionality of the quadratics is needed. The untouched power
of the linear-plus-root factor imposes no coefficient equation. -/
def rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers : CalculusRule :=
  { rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting with
    id := "integration.rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers"
    result := .app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m"))
      (.pow (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "m")) (.int (-1)))) (.var "I1")
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "c") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.int 0),
      .ne (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.int 0)]
    description := "Rewriting proportional quadratic powers" }

def rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.heads : List HeadSemantics := []

theorem rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.heads rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers_holds_off_all_cuts

theorem rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers.heads rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers .real :=
  rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers_holds_real

/-- Only the proportionality of the quadratics is needed. The untouched power
of the linear-plus-root factor imposes no coefficient equation. -/
def rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers : CalculusRule :=
  { rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting with
    id := "integration.rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers"
    result := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "i") (.pow (.var "x") (.int 2)))) (.var "m"))
      (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "m")) (.int (-1)))) (.var "I1")
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "i"))) (.int 0),
      .ne (.app2 .mul (.var "i") (.pow (.var "c") (.int (-1)))) (.int 0)]
    description := "Rewriting proportional quadratic powers" }

def rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.heads : List HeadSemantics := []

theorem rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.heads rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers_holds_off_all_cuts


theorem rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers.heads rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers .real :=
  rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers_holds_real

private def proportionalPowerSampleReal : String → ℝ
  | "a" | "b" | "g" | "h" => 0
  | "m" | "e" => 2
  | _ => 1

/-- The untouched factor is defined although `e² ≠ cf²`. -/
private theorem proportional_power_023_applies_real :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := proportionalPowerSampleReal
    let r := rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.conditions.head! := by
  dsimp only
  simp only [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers, rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting, List.head!_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [proportionalPowerSampleReal, PowerExtension.realWithHeads,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_neg_one]

/-- The untouched factor is defined although `e² ≠ cf²`. -/
private theorem proportional_power_024_applies_real :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := proportionalPowerSampleReal
    let r := rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.conditions.head! := by
  dsimp only
  simp only [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers, rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting, List.head!_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [proportionalPowerSampleReal, PowerExtension.realWithHeads,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_neg_one]

/-- The untouched factor is defined although `e² ≠ cf²`. -/
private theorem proportional_power_025_applies_real :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := proportionalPowerSampleReal
    let r := rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.conditions.head! := by
  exact proportional_power_023_applies_real

/-- The untouched factor is defined although `e² ≠ cf²`. -/
private theorem proportional_power_026_applies_real :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := proportionalPowerSampleReal
    let r := rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.conditions.head! := by
  exact proportional_power_024_applies_real

private def proportionalPowerSampleComplex : String → ℂ
  | "a" | "b" | "g" | "h" => 0
  | "m" | "e" => 2
  | _ => 1

/-- The untouched factor is defined although `e² ≠ cf²`. -/
private theorem proportional_power_023_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := proportionalPowerSampleComplex
    let r := rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.conditions.head! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers, rubi01_04_03Rule023QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting, List.head!_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [proportionalPowerSampleComplex, PowerExtension.complexWithHeads,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff,
    ComplexFunctions.sqrt, Complex.slitPlane, Complex.cpow_neg_one]

/-- The untouched factor is defined although `e² ≠ cf²`. -/
private theorem proportional_power_024_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := proportionalPowerSampleComplex
    let r := rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.conditions.head! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers, rubi01_04_03Rule024QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting, List.head!_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [proportionalPowerSampleComplex, PowerExtension.complexWithHeads,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff,
    ComplexFunctions.sqrt, Complex.slitPlane, Complex.cpow_neg_one]

/-- The untouched factor is defined although `e² ≠ cf²`. -/
private theorem proportional_power_025_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := proportionalPowerSampleComplex
    let r := rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewritingProportionalPowers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_04_03Rule025QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticRewriting.conditions.head! := by
  exact proportional_power_023_applies_complex

/-- The untouched factor is defined although `e² ≠ cf²`. -/
private theorem proportional_power_026_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := proportionalPowerSampleComplex
    let r := rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewritingProportionalPowers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_04_03Rule026QuadraticBinomialPowerTimesPowerOfSumOfXAndSqrtQuadraticBinomialRewriting.conditions.head! := by
  exact proportional_power_024_applies_complex

end OSR.Rubi
