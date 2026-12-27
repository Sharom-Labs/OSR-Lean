module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedConstantFactor
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.OffCutWeights
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction

@[expose] public section

/-!
# Rubi section 4.1.2.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
        rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.body) rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.result rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨u0, h1, h2, h3⟩ := hF
  have s := L.fn.sq (e + f * x)
  have r1 := L.root_sq _ h1
  have r2 := L.root_sq _ h2
  have k : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) =
      a * c * I.cos (e + f * x) ^ 2 := by grind
  have n1 := L.root_ne_zero h1 u0
  have n2 := L.ne_zero_of_root_ne_zero h2 h3
  have w0 : I.cos (e + f * x) ≠ 0 := by grind
  have l := logDeriv_eq_half_sum_of_conjugate_product (s' := I.cos (e + f * x) * f) (w' := -I.sin (e + f * x) * f)
    (b := b) (d := d) u0 n2 w0 k (by grind)
  refine ⟨by grind, by grind, by grind, ?_⟩
  generalize I.root (a + b * I.sin (e + f * x)) 2 = X1 at *
  generalize I.root (c + d * I.sin (e + f * x)) 2 = X2 at *
  generalize a + b * I.sin (e + f * x) = U at *
  generalize c + d * I.sin (e + f * x) = V at *
  rw [show a * c * I.cos (e + f * x) * (X1 * X2)⁻¹ * (I.cos (e + f * x) * V⁻¹) =
    a * c * I.cos (e + f * x) ^ 2 * (X1 * X2 * V)⁻¹ by field_simp, ← k]
  subst r1
  field_simp
  simp

theorem rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.heads rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.realWithHeads E)
    (by decide) (by decide) (by decide) (by decide)
    fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))⟩,
    (rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.heads rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.complexWithHeads E)
    (by decide) (by decide) (by decide) (by decide)
    fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))⟩,
    (rubi04_01_02_01Rule004SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.conditions rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.body F'
      [((.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul
        (.app2 .mul (.int (-1)) (.var "d")) (.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.conditions F' rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.result rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (c + (d * I.sin ((e + (f * x))))) = ((-1)) *
      ((((-1) * c) + (((-1) * d) * I.sin ((e + (f * x)))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * I.sin ((e + (f * x))))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * I.sin ((e + (f * x)))))) 2 := by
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
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root ((((-1) * c) + (((-1) * d) * I.sin ((e + (f * x)))))) 2 *
      (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ *
      (I.root ((((-1) * c) + (((-1) * d) * I.sin ((e + (f * x)))))) 2)⁻¹ =
      (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (d * (I.cos (e + (f * x)) * (f * 1))))
      (v' := (((-1) * d) * (I.cos (e + (f * x)) * (f * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (I.root ((a + (b * I.sin ((e + (f * x)))))) 2) * h5

theorem rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.conditions rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.body rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting] at hc'
  simp only [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting] at hv ⊢,
      (((hasNonzeroDerivativeNear_sin ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := ((-1) * (env "d"))) (by
      slope_values [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting] at hc
      grind)).const_add (((-1) * (env "c")))).congr fun v => by
      slope_values [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.heads rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.heads]) rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting]))

theorem rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting.conditions rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting.body F'
      [((.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul
        (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting.conditions F' rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting.result rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * I.sin ((e + (f * x))))) = ((-1)) *
      ((((-1) * a) + (((-1) * b) * I.sin ((e + (f * x)))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * I.sin ((e + (f * x))))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((a + (b * I.sin ((e + (f * x)))))) 2 := by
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
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root ((((-1) * a) + (((-1) * b) * I.sin ((e + (f * x)))))) 2 *
      (I.root ((a + (b * I.sin ((e + (f * x)))))) 2)⁻¹ *
      (I.root ((((-1) * a) + (((-1) * b) * I.sin ((e + (f * x)))))) 2)⁻¹ =
      (I.root ((a + (b * I.sin ((e + (f * x)))))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * (I.cos (e + (f * x)) * (f * 1))))
      (v' := (((-1) * b) * (I.cos (e + (f * x)) * (f * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) *
            (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((c + (d * I.sin ((e + (f * x))))))
            2)⁻¹ * h5)

theorem rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting.conditions rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting.body rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting] at hc'
  simp only [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting] at hv ⊢,
      (((hasNonzeroDerivativeNear_sin ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := ((-1) * (env "b"))) (by
      slope_values [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting] at hc
      grind)).const_add (((-1) * (env "a")))).congr fun v => by
      slope_values [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting.heads rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting.heads]) rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting]))

theorem rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting.conditions rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting.body F'
      [((.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))])
        :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting.conditions F' rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting.result rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (b * I.sin ((e + (f * x)))) = ((-1)) * ((((-1) * b) * I.sin ((e + (f * x))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (b * I.sin ((e + (f * x)))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((b * I.sin ((e + (f * x))))) 2 := by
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
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root ((b * I.sin ((e + (f * x))))) 2 * (I.root ((((-1) * b) * I.sin ((e + (f * x)))))
      2)⁻¹ * I.root ((((-1) * b) * I.sin ((e + (f * x))))) 2 = I.root ((b * I.sin ((e + (f * x)))))
      2 := by
    rw [mul_assoc, inv_mul_cancel₀ rv0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * (I.cos (e + (f * x)) * (f * 1))))
      (v' := (((-1) * b) * (I.cos (e + (f * x)) * (f * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination 2⁻¹ * l
  · linear_combination (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ * h5

theorem rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting.conditions rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting.body rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting] at hc'
  simp only [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting] at hv ⊢,
      (((hasNonzeroDerivativeNear_sin ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := ((-1) * (env "b"))) (by
      slope_values [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting] at hc
      grind)).const_add (0)).congr fun v => by
      slope_values [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting.heads rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting.heads]) rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting]))

theorem rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting.conditions rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting.body F'
      [((.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app1 .sin
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))])
        :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting.conditions F' rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting.result rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (d * I.sin ((e + (f * x)))) = ((-1)) * ((((-1) * d) * I.sin ((e + (f * x))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d * I.sin ((e + (f * x)))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((d * I.sin ((e + (f * x))))) 2 := by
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
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root ((((-1) * d) * I.sin ((e + (f * x))))) 2 *
      (I.root ((d * I.sin ((e + (f * x))))) 2)⁻¹ * (I.root ((((-1) * d) * I.sin ((e + (f * x)))))
      2)⁻¹ = (I.root ((d * I.sin ((e + (f * x))))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (d * (I.cos (e + (f * x)) * (f * 1))))
      (v' := (((-1) * d) * (I.cos (e + (f * x)) * (f * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((a + (b * I.sin ((e + (f * x)))))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) *
            (I.root ((a + (b * I.sin ((e + (f * x)))))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((a + (b * I.sin ((e + (f * x))))))
            2)⁻¹ * h5)

theorem rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting.conditions rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting.body rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting] at hc'
  simp only [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting] at hv ⊢,
      (((hasNonzeroDerivativeNear_sin ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := ((-1) * (env "d"))) (by
      slope_values [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting] at hc
      grind)).const_add (0)).congr fun v => by
      slope_values [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting.heads rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting.heads]) rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting]))

theorem rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting.conditions rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "c") (.pow (.app2 .add (.var "c") (.var "d")) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "c") (.var "d")) (.int (-1))))
        (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting.conditions F' rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting.result
      rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
      "osrIntegral1" = osrIntegral1 at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : ((c + d) : 𝕜) ≠ 0 := by simp_all
  have e0 : (c + (d * I.sin ((e + (f * x))))) = ((c + d)) *
      (((c * ((c + d))⁻¹) + ((d * ((c + d))⁻¹) * I.sin ((e + (f * x)))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((c + (d * I.sin ((e + (f * x))))) * ((c + d))⁻¹) =
      ((c * ((c + d))⁻¹) + ((d * ((c + d))⁻¹) * I.sin ((e + (f * x))))) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * I.sin ((e + (f * x))))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * I.sin ((e + (f * x)))))) 2 := by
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
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root (((c * ((c + d))⁻¹) + ((d * ((c + d))⁻¹) * I.sin ((e + (f * x)))))) 2 *
      (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ *
      (I.root (((c * ((c + d))⁻¹) + ((d * ((c + d))⁻¹) * I.sin ((e + (f * x)))))) 2)⁻¹ =
      (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (d * (I.cos (e + (f * x)) * (f * 1))))
      (v' := ((d * (I.cos (e + (f * x)) * (f * 1))) * ((c + d))⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : (c + d) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * ((a + (b * I.sin ((e + (f * x))))))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((a + (b * I.sin ((e + (f * x))))))⁻¹ *
            h5
      | (simp only [mul_inv]; linear_combination (1) * ((a + (b * I.sin ((e + (f * x))))))⁻¹ * h5)

theorem rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting.heads rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting .real :=
    by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting.heads], fun E _ => rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting_holds_of_laws
      (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (env "c" + env "d") := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
      "osrIntegral1" = osrIntegral1 at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (c + (d * (FieldInterpretation.real.withHeadInterpretation E).sin ((e + (f * x))))) = ((c + d)) *
      (((c * ((c + d))⁻¹) + ((d * ((c + d))⁻¹) * (FieldInterpretation.real.withHeadInterpretation E).sin ((e + (f * x)))))) :=
      by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * (FieldInterpretation.real.withHeadInterpretation E).sin ((e + (f * x))))) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind)
      (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
    "x"
    rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting.conditions rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting.body rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting] at hc'
  simp only [rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_sin ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := ((env "d") * (((env "c") + (env "d")))⁻¹)) (by
      slope_values [rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting] at hc
      grind)).const_add (((env "c") * (((env "c") + (env "d")))⁻¹))).congr fun v => by
      slope_values [rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting.heads rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting
    .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting.heads]) rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi04_01_02_01Rule075OneOverProductOfLinearInSinAndSqrtOfLinearInSinRewriting]))

theorem rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body F'
      [((.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "n")),
        ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions F' rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.result rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n at *
  obtain ⟨q1, q2⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨h1, d1, h2⟩ := hF
  have s0 := L.pow.ne_zero _ _ z1
  have b0 := L.pow.ne_zero _ _ z2
  have a0 := L.pow.ne_zero _ _ h2
  have u1 := L.alg.ne_zero _ _ z1
  have u2 := L.alg.ne_zero _ _ z2
  have D := FunctionHasDerivativeAt.csc L.fn d1 rfl
  have l := logarithmic_derivative_mul_sub_eq_zero n s0 a0 (z := d + c * (I.sin (e + f * x))) (by
      rw [L.fn.csc_eq]
      field_simp
      ring)
    (u' := (I.cos (e + f * x)) * f) (v' := d * (-((I.fn .csc (e + f * x)) * (I.fn .cot (e + f * x)))
      * f)) (z' := c * ((I.cos (e + f * x)) * f)) (by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      ring)
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  field_simp

theorem rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hc'
  simp only [rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "c")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.heads rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.heads]) rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewriting]))

theorem rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.conditions rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "n")),
        ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .cos
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.conditions F' rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.result rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n at *
  obtain ⟨q1, q2⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨h1, d1, h2⟩ := hF
  have s0 := L.pow.ne_zero _ _ z1
  have b0 := L.pow.ne_zero _ _ z2
  have a0 := L.pow.ne_zero _ _ h2
  have u1 := L.alg.ne_zero _ _ z1
  have u2 := L.alg.ne_zero _ _ z2
  have D := FunctionHasDerivativeAt.sec L.fn d1 rfl
  have l := logarithmic_derivative_mul_sub_eq_zero n s0 a0 (z := d + c * (I.cos (e + f * x))) (by
      rw [L.fn.sec_eq]
      field_simp
      ring)
    (u' := -(I.sin (e + f * x)) * f) (v' := d * ((I.fn .sec (e + f * x)) * (I.tan (e + f * x)) * f))
      (z' := c * (-(I.sin (e + f * x)) * f)) (by
      rw [L.fn.sec_eq, L.fn.tan_eq]
      field_simp
      ring)
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  field_simp

theorem rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.conditions rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.body rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting] at hc'
  simp only [rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "c")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.heads rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.heads]) rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewriting]))

theorem rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))),
        (.app2 .mul (.int 2) (.var "m"))), ((.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x")))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting.conditions F' rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting.result rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n at *
  obtain ⟨⟨k0, j, hj⟩, q1, q2, f0, a0, b0, c0, d0⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨h1, h2⟩ := hF
  generalize I.ext.fn "k" [m] = K at *
  subst hj
  have s := L.fn.sq (e + f * x)
  have q3 : a * c + b * d = 0 := mul_left_cancel₀ a0 (by linear_combination c * q2 + b * q1)
  have eq : (a + b * (I.sin (e + f * x))) * (c + d * (I.sin (e + f * x))) = a * c *
      (I.cos (e + f * x)) ^ 2 := by
    linear_combination (I.sin (e + f * x)) * q1 + (I.sin (e + f * x)) ^ 2 * q3 - a * c * s
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, e1⟩ := L.conjugate_pow_mul_eq_of_product_eq_square (K := (j : 𝕜)) rfl h1 z2
    (w := (I.cos (e + f * x))) (c := a * c) (fun _ => z1) (by simp [*]) (by
      first | exact eq | (rw [eq]; field_simp))
  have w1 : (I.cos (e + f * x)) ≠ 0 := by simp_all
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * (j : 𝕜)) u0 v0 eq.symm (u' := b * ((I.cos (e + f * x)) * f))
    (v' := d * ((I.cos (e + f * x)) * f)) (z' := a * c *
      (2 * (I.cos (e + f * x)) * (-(I.sin (e + f * x)) * f))) (by
      linear_combination -(I.cos (e + f * x)) * f * q1 - 2 * (I.cos (e + f * x)) *
        (I.sin (e + f * x)) * f * q3)
  have l2 : a * c * (2 * (I.cos (e + f * x)) * (-(I.sin (e + f * x)) * f)) *
      (a * c * (I.cos (e + f * x)) ^ 2)⁻¹ =
      2 * (-(I.sin (e + f * x)) * f * ((I.cos (e + f * x)))⁻¹) := by field_simp
  rw [l2] at l
  obtain ⟨d5, e2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (n + -1 * m) h2 z2 (by push_cast; ring)
  have i1 := L.pow.int_defined a j a0
  have i2 := L.pow.int_defined c j c0
  have n1 := L.alg.ne_zero _ _ d4
  have n2 := L.alg.ne_zero _ _ z2
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  rw [mul_zpow] at e1
  rw [e2, L.pow.pow_int, L.pow.pow_int]
  simp only [zpow_neg, zpow_one, zpow_zero, mul_one]
  generalize P.pow ((I.cos (e + f * x))) (2 * (m + -1 * (j : 𝕜))) = X1 at *
  generalize P.pow ((I.cos (e + f * x))) (2 * m) = X2 at *
  generalize P.pow (c + d * (I.sin (e + f * x))) (m + -1 * (j : 𝕜)) = X3 at *
  generalize P.pow (c + d * (I.sin (e + f * x))) m = X4 at *
  generalize P.pow (c + d * (I.sin (e + f * x))) n = X5 at *
  generalize P.pow (a + b * (I.sin (e + f * x))) (m + -1 * (j : 𝕜)) = X6 at *
  generalize P.pow (a + b * (I.sin (e + f * x))) m = X7 at *
  field_simp
  linear_combination X5 * e1

theorem rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting.body rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting] at hc'
  simp only [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting] at hv ⊢
      try grind,
      ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_add
        (0)).congr fun v => by
      slope_values [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v => by
      slope_values [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting.heads rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting.heads]) rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting]))

end OSR.Rubi
