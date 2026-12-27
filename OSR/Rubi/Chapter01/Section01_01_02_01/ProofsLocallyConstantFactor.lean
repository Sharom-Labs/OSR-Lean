module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRules002To033
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.2.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting.conditions rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1)))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting.conditions F' rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting.result rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b at *
  have a0 : a ≠ 0 := by grind
  have d2 := hz
  have e : a + b * x ^ 2 = a * (1 + b * x ^ 2 * a⁻¹) := by field_simp
  have d1 : P.powDefined (a + b * x ^ 2) (5 * 4⁻¹) :=
    hF.1.resolve_left fun ⟨k, hk, _⟩ => natCast_div_four_ne_int 5 (by decide) ⟨k, by exact_mod_cast hk⟩
  have u0 := L.pow.ne_zero _ _ d1
  have v0 := L.pow.ne_zero _ _ d2
  have h3 := L.alg.ne_zero _ _ d2
  have s : ∀ {u : 𝕜}, P.powDefined u (5 * 4⁻¹) → P.powDefined u (1 * 4⁻¹) ∧
      P.pow u (5 * 4⁻¹) = P.pow u (1 * 4⁻¹) * u := fun {u} h => by
    have e2 : (5 : 𝕜) * 4⁻¹ = 1 * 4⁻¹ + 1 := by norm_num
    rw [e2] at h ⊢
    exact ⟨L.powDefined_add_one_iff.1 h, L.pow_add_one (L.pow.ne_zero _ _ h)⟩
  obtain ⟨d3, e3⟩ := s d1
  obtain ⟨d4, e4⟩ := s d2
  have h4 := L.alg.ne_zero _ _ d3
  have h5 := L.alg.ne_zero _ _ d4
  refine ⟨by grind, by grind, by grind, ?_⟩
  rw [e3, e4]
  generalize P.pow (1 + b * x ^ 2 * a⁻¹) (1 * 4⁻¹) = X1 at *
  generalize P.pow (a + b * x ^ 2) (1 * 4⁻¹) = X2 at *
  generalize 1 + b * x ^ 2 * a⁻¹ = X3 at *
  rw [e]
  field_simp

theorem rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting.heads rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting.heads], fun E _ => rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting] at hc hx ⊢
  have a0 : 0 < env "a" := by
    have h := exprValue_pos_of_ln_defined_real hc.1
    slope_values [rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting] at h
    exact h
  generalize env "a" = a, env "b" = b at *
  have hT : (PowerExtension.realWithHeads E).powDefined (a + b * x ^ 2) (5 * 4⁻¹) :=
    hx.1.resolve_left fun ⟨k, hk, _⟩ => natCast_div_four_ne_int 5 (by decide) ⟨k, by exact_mod_cast hk⟩
  have u0 : 0 < a + b * x ^ 2 := hT.resolve_right fun ⟨_, k, hk⟩ =>
    natCast_div_four_ne_int 5 (by decide) ⟨k, by exact_mod_cast hk⟩
  have h3 : 0 < 1 + b * x ^ 2 * a⁻¹ := by
    rw [show 1 + b * x ^ 2 * a⁻¹ = (a + b * x ^ 2) * a⁻¹ by field_simp]
    positivity
  exact .inl h3

theorem rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting.conditions rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting.body rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  simp only [rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have hc' := hc
  slope_values [rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting] at hc'
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting] at hv ⊢
      grind,
      (hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv hc'.2.1 hc'.2.2).congr fun v => by
      slope_values [rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting.heads rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting.heads]) rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_01Rule007OneOverFractionalPowerOfQuadraticBinomialRewriting]))

theorem rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting.conditions rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting.conditions F' rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting.result rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b at *
  have a0 : a ≠ 0 := by grind
  have d2 := hz
  have e : a + b * x ^ 2 = a * (1 + b * x ^ 2 * a⁻¹) := by field_simp
  have d1 : P.powDefined (a + b * x ^ 2) (1 * 4⁻¹) :=
    hF.1.resolve_left fun ⟨k, hk, _⟩ => natCast_div_four_ne_int 1 (by decide) ⟨k, by exact_mod_cast hk⟩
  have u0 := L.pow.ne_zero _ _ d1
  have v0 := L.pow.ne_zero _ _ d2
  have h3 := L.alg.ne_zero _ _ d2
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting.heads rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting.heads], fun E _ => rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting] at hc hx ⊢
  have a0 : 0 < env "a" := by
    have h := exprValue_pos_of_ln_defined_real hc.1
    slope_values [rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting] at h
    exact h
  generalize env "a" = a, env "b" = b at *
  have hT : (PowerExtension.realWithHeads E).powDefined (a + b * x ^ 2) (1 * 4⁻¹) :=
    hx.1.resolve_left fun ⟨k, hk, _⟩ => natCast_div_four_ne_int 1 (by decide) ⟨k, by exact_mod_cast hk⟩
  have u0 : 0 < a + b * x ^ 2 := hT.resolve_right fun ⟨_, k, hk⟩ =>
    natCast_div_four_ne_int 1 (by decide) ⟨k, by exact_mod_cast hk⟩
  have h3 : 0 < 1 + b * x ^ 2 * a⁻¹ := by
    rw [show 1 + b * x ^ 2 * a⁻¹ = (a + b * x ^ 2) * a⁻¹ by field_simp]
    positivity
  exact .inl h3

theorem rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting.conditions rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting.body rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  simp only [rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have hc' := hc
  slope_values [rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting] at hc'
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting] at hv ⊢
      grind,
      (hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv hc'.2.1 hc'.2.2).congr fun v => by
      slope_values [rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting.heads rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting.heads]) rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_01Rule021OneOverFourthRootOfQuadraticBinomialRewriting]))

theorem rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting.conditions rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1)))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting.conditions F' rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting.result rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b at *
  have a0 : a ≠ 0 := by grind
  have d2 := hz
  have e : a + b * x ^ 2 = a * (1 + b * x ^ 2 * a⁻¹) := by field_simp
  have d1 : P.powDefined (a + b * x ^ 2) (3 * 4⁻¹) :=
    hF.1.resolve_left fun ⟨k, hk, _⟩ => natCast_div_four_ne_int 3 (by decide) ⟨k, by exact_mod_cast hk⟩
  have u0 := L.pow.ne_zero _ _ d1
  have v0 := L.pow.ne_zero _ _ d2
  have h3 := L.alg.ne_zero _ _ d2
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting.heads rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting.heads], fun E _ => rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting] at hc hx ⊢
  have a0 : 0 < env "a" := by
    have h := exprValue_pos_of_ln_defined_real hc.1
    slope_values [rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting] at h
    exact h
  generalize env "a" = a, env "b" = b at *
  have hT : (PowerExtension.realWithHeads E).powDefined (a + b * x ^ 2) (3 * 4⁻¹) :=
    hx.1.resolve_left fun ⟨k, hk, _⟩ => natCast_div_four_ne_int 3 (by decide) ⟨k, by exact_mod_cast hk⟩
  have u0 : 0 < a + b * x ^ 2 := hT.resolve_right fun ⟨_, k, hk⟩ =>
    natCast_div_four_ne_int 3 (by decide) ⟨k, by exact_mod_cast hk⟩
  have h3 : 0 < 1 + b * x ^ 2 * a⁻¹ := by
    rw [show 1 + b * x ^ 2 * a⁻¹ = (a + b * x ^ 2) * a⁻¹ by field_simp]
    positivity
  exact .inl h3

theorem rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting.conditions rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting.body rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  simp only [rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have hc' := hc
  slope_values [rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting] at hc'
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting] at hv ⊢
      grind,
      (hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv hc'.2.1 hc'.2.2).congr fun v => by
      slope_values [rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting.heads rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting.heads]) rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_01Rule025OneOverQuadraticBinomialToThreeFourthsRewriting]))

theorem rubi01_01_02_01Rule001XPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_01Rule001XPowerRewriting.conditions rubi01_01_02_01Rule001XPowerRewriting.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule001XPowerRewriting.conditions F' rubi01_01_02_01Rule001XPowerRewriting.result rubi01_01_02_01Rule001XPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_01Rule001XPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hc
  subst hj1
  have a0 : PowerEquals P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  obtain ⟨d1, w1⟩ := (((PowerEquals.int L x0 j1).zpow L (-2)).add L a0).congr
      (b := (2 * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  have d2 := a0.1
  have e0 : (b * (x) ^ 2) = (b) * x ^ 2 := by
    try simp only [w1]
    all_goals try generalize P.pow x ((2 * p)) = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((b * (x) ^ 2)) (p) (P.pow ((b * (x) ^ 2)) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  obtain ⟨d4, w4⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c41 := L.pow.int_defined (b) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (b * (x) ^ 2) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w4 ⊢
    try simp only [w1, w4, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w1, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow u0b (p) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_02_01Rule001XPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_01Rule001XPowerRewriting.conditions rubi01_01_02_01Rule001XPowerRewriting.body rubi01_01_02_01Rule001XPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_01Rule001XPowerRewriting] at hc'
  simp only [rubi01_01_02_01Rule001XPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_01Rule001XPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_02_01Rule001XPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_01Rule001XPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule001XPowerRewriting.heads rubi01_01_02_01Rule001XPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_01Rule001XPowerRewriting.heads]) rubi01_01_02_01Rule001XPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_01Rule001XPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_01Rule001XPowerRewriting]))

end OSR.Rubi
