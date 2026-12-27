module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.OffCutComplex
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedLocallyConstantFactor
public import OSR.Toolkit.NoCommonDomain
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.SineConstantCuts
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! The sine sign flips preserve the entire numerator and also allow a constant off-cut radicand. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator`, with the condition in the older form: the power has a value off the cut only. -/
def rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers : CalculusRule :=
  { rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting with
    id := "integration.rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers"
    conditions := [.or (.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)) (.defined (.pow (.app2 .add (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.var "e")))) (.pow (.int 2) (.int (-1)))))]
    description := "Sine sign flip with independent numerator coefficients" }

def rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.heads : List HeadSemantics := []

private theorem rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.conditions rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.body F'
      [((.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))])
        :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.conditions F' rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.result rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env _ x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting] at hF ⊢
  slope_values [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting] at hF hz ⊢
  generalize env "A" = A, env "B" = B, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" =
      f at *
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (b * I.sin ((e + (f * x)))) = ((-1)) * ((((-1) * b) * I.sin ((e + (f * x))))) := by
    ring
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (b * I.sin ((e + (f * x)))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have nq := not_integer (x := ((3 * (2)⁻¹) : 𝕜)) 3 2 (by decide) (by norm_num)
  have h1 : P.powDefined (b * I.sin ((e + (f * x)))) (3 * (2)⁻¹) := by grind
  have ru := L.root_of_half _ _ 2 h1 (by push_cast; norm_num)
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  obtain ⟨-, -, a1⟩ := L.pow_int_add_half_of_powDefined (m := (3 * (2)⁻¹)) (j := 1) (by push_cast; norm_num) h1
  obtain ⟨-, -, a2⟩ := L.pow_int_add_half_of_powDefined (m := (3 * (2)⁻¹)) (j := 1) (by push_cast; norm_num)
      (L.root_pow _ (3 * (2)⁻¹) rv v0)
  have d3 := L.root_pow _ (3 * (2)⁻¹) rv v0
  have d4 := L.alg.ne_zero _ _ d3
  have h5 : (-1) * I.root ((((-1) * b) * I.sin ((e + (f * x))))) 2 *
      (I.root ((b * I.sin ((e + (f * x))))) 2)⁻¹ * (P.pow ((((-1) * b) * I.sin ((e + (f * x)))))
      (3 * (2)⁻¹))⁻¹ = (P.pow ((b * I.sin ((e + (f * x))))) (3 * (2)⁻¹))⁻¹ := by
    rw [a1, a2, zpow_one, zpow_one]
    generalize I.root ((((-1) * b) * I.sin ((e + (f * x))))) 2 = r at rv0 ⊢
    generalize I.root ((b * I.sin ((e + (f * x))))) 2 = s at ru0 ⊢
    rw [e0]
    generalize ((((-1) * b) * I.sin ((e + (f * x))))) = v at v0 ⊢
    field_simp
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * (I.cos (e + (f * x)) * (f * 1))))
      (v' := (((-1) * b) * (I.cos (e + (f * x)) * (f * 1)))) u0 v0 e0 (by
    ring)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (-2⁻¹) * l
  · linear_combination ((A + (B * I.sin ((e + (f * x)))))) *
        (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ * h5

private theorem rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.conditions rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.body rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.offCutComplex := by
  refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t _ e he => ?_
  simp only [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  simp only [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers] at hc
  slope_values [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting] at hc
  have aux : (env "b" ≠ 0 ∧ env "f" ≠ 0) ∨ (0 + (-1 * env "b") * Complex.sin (env "e") ∈ Complex.slitPlane) := by
    rcases hc with h | h
    · exact .inl (mul_ne_zero_iff.mp h)
    · right
      have hd (z : ℂ) (hz : z = 0 + (-1 * env "b") * Complex.sin (env "e")) :
          DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
            (Function.update env "z" z) (.pow (.var "z") (.pow (.int 2) (.int (-1)))) := by
        change DefinedWithPowers _ _ _ _ at h
        read_rule at h ⊢
        simpa [hz, show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl] using h
      exact slit_plane_of_half_power_defined E _ env (hd _ rfl)
  have hh : ((-1 * env "b") ≠ 0 ∧ env "f" ≠ 0) ∨
      ((-1 * env "b") * env "f" = 0 ∧ 0 + (-1 * env "b") * Complex.sin (env "e") ∈ Complex.slitPlane) := by
    by_cases h : env "b" ≠ 0 ∧ env "f" ≠ 0
    · exact .inl ⟨mul_ne_zero (by norm_num) h.1, h.2⟩
    · exact .inr ⟨by by_contra hn; exact h ⟨fun hz => hn (by simp [hz]), fun hz => hn (by simp [hz])⟩, aux.resolve_left h⟩
  refine ⟨.of_forall fun w => by slope_values [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting], ?_⟩
  have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" w)
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) =
      0 + (-1 * env "b") * Complex.sin (env "e" + env "f" * w) := by
    slope_values [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
    rfl
  simpa only [heq] using sine_affine_varies_or_slit _ _ _ _ t hh

theorem rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers_holds_complex : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.heads rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.heads]) rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers]))

theorem rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator_no_common_real_domain_without_conditions :
    CalculusRule.NoCommonRealDomain [] { rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers with conditions := [] } := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, hI⟩ := hO
  have hA : w "A" = env "A" := by rw [hw "A" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have hB : w "B" = env "B" := by rw [hw "B" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have hd : w "d" = env "d" := by rw [hw "d" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have he : w "e" = env "e" := by rw [hw "e" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have hf : w "f" = env "f" := by rw [hw "f" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have hI := hI _ (List.mem_singleton_self _)
  simp only [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting] at hF hR hI
  simp only [DefinedWithPowers, evalWithPowers, hA, hB, hb, hc, hd, he, hf, hx, List.lookup, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hR hI
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hF hR hI
  grind

/-- `rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator`, with the condition in the older form: the power has a value off the cut only. -/
def rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers : CalculusRule :=
  { rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting with
    id := "integration.rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers"
    conditions := [.or (.ne (.app2 .mul (.var "d") (.var "f")) (.int 0)) (.defined (.pow (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app1 .sin (.var "e")))) (.pow (.int 2) (.int (-1)))))]
    description := "Sine sign flip with independent numerator coefficients" }

def rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.heads : List HeadSemantics := []

private theorem rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.conditions rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.body F'
      [((.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul
        (.app2 .mul (.int (-1)) (.var "d")) (.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.conditions F' rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.result rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env _ x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting] at hF ⊢
  slope_values [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting] at hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f at *
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (c + (d * I.sin ((e + (f * x))))) = ((-1)) *
      ((((-1) * c) + (((-1) * d) * I.sin ((e + (f * x)))))) := by
    ring
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * I.sin ((e + (f * x))))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * I.sin ((e + (f * x)))))) 2 := by
    grind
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
    ring)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (-2⁻¹) * l
  · linear_combination ((A + (B * I.sin ((e + (f * x)))))) *
        (P.pow ((a + (b * I.sin ((e + (f * x)))))) ((3 * (2)⁻¹)))⁻¹ * h5

private theorem rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.conditions rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.body rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.offCutComplex := by
  refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t _ e he => ?_
  simp only [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  simp only [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers] at hc
  slope_values [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting] at hc
  have aux : (env "d" ≠ 0 ∧ env "f" ≠ 0) ∨ ((-1 * env "c") + (-1 * env "d") * Complex.sin (env "e") ∈ Complex.slitPlane) := by
    rcases hc with h | h
    · exact .inl (mul_ne_zero_iff.mp h)
    · right
      have hd (z : ℂ) (hz : z = (-1 * env "c") + (-1 * env "d") * Complex.sin (env "e")) :
          DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
            (Function.update env "z" z) (.pow (.var "z") (.pow (.int 2) (.int (-1)))) := by
        change DefinedWithPowers _ _ _ _ at h
        read_rule at h ⊢
        simpa [hz, show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl] using h
      exact slit_plane_of_half_power_defined E _ env (hd _ rfl)
  have hh : ((-1 * env "d") ≠ 0 ∧ env "f" ≠ 0) ∨
      ((-1 * env "d") * env "f" = 0 ∧ (-1 * env "c") + (-1 * env "d") * Complex.sin (env "e") ∈ Complex.slitPlane) := by
    by_cases h : env "d" ≠ 0 ∧ env "f" ≠ 0
    · exact .inl ⟨mul_ne_zero (by norm_num) h.1, h.2⟩
    · exact .inr ⟨by by_contra hn; exact h ⟨fun hz => hn (by simp [hz]), fun hz => hn (by simp [hz])⟩, aux.resolve_left h⟩
  refine ⟨.of_forall fun w => by slope_values [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting], ?_⟩
  have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" w)
      (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) =
      (-1 * env "c") + (-1 * env "d") * Complex.sin (env "e" + env "f" * w) := by
    slope_values [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
    rfl
  simpa only [heq] using sine_affine_varies_or_slit _ _ _ _ t hh

theorem rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers_holds_complex : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.heads rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.heads]) rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers]))

theorem rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator_no_common_real_domain_without_conditions :
    CalculusRule.NoCommonRealDomain [] { rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers with conditions := [] } := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, hI⟩ := hO
  have hA : w "A" = env "A" := by rw [hw "A" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have hB : w "B" = env "B" := by rw [hw "B" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have hd : w "d" = env "d" := by rw [hw "d" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have he : w "e" = env "e" := by rw [hw "e" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have hf : w "f" = env "f" := by rw [hw "f" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have hI := hI _ (List.mem_singleton_self _)
  simp only [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting] at hF hR hI
  simp only [DefinedWithPowers, evalWithPowers, hA, hB, ha, hb, hc, hd, he, hf, hx, List.lookup, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hR hI
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hF hR hI
  grind

private noncomputable def sineNumeratorSample030 : String → ℂ
  | "b" => Complex.I
  | "e" => (↑(Real.pi / 2) : ℂ)
  | "A" => 2
  | "B" => 1
  | "c" => 1
  | _ => 0

/-- Unequal numerator coefficients and a constant new radicand off its cut. -/
private theorem sine_numerator_030_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := sineNumeratorSample030
    let r := rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting.conditions[0]! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting, List.getElem!_cons_zero,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [sineNumeratorSample030, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.sin_ofReal_re,
    ← Complex.ofReal_sin, Real.sin_pi_div_two, ComplexFunctions.sqrt, Complex.cpow_ne_zero_iff]
  exact (intValue?_eq_some_iff _ _).2 (by norm_num)


private def sineNumeratorSample032 : String → ℂ
  | "c" => Complex.I
  | "a" => 1
  | "A" => 2
  | "B" => 1
  | _ => 0

/-- Unequal numerator coefficients and a constant new radicand off its cut. -/
private theorem sine_numerator_032_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := sineNumeratorSample032
    let r := rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting.conditions[0]! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting, List.getElem!_cons_zero,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [sineNumeratorSample032, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.sin_ofReal_re,
    ← Complex.ofReal_sin, Real.sin_pi_div_two, ComplexFunctions.sqrt, Complex.cpow_ne_zero_iff]
  exact (intValue?_eq_some_iff _ _).2 (by norm_num)


/-- The sign flip leaves the numerator unchanged; the new base may be constant off its cut. -/
def rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator : CalculusRule :=
  { rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers with
    id := "integration.rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator"
    conditions := [.or (.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)) (.offCutComplex (.app2 .add (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.var "e")))))] }

noncomputable def rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator_no_common_real_domain :
    rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.NoCommonRealDomain rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.heads :=
  .of_no_conditions (r := { rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers with conditions := [] }) rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator_no_common_real_domain_without_conditions rfl (by decide)

theorem rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator_holds_complex :
    rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.heads .complex := .of_off_all_cuts (by decide) <|
  OSR.FractionalPower.holdsOffAllCutsWithHeads_of_constants_off_cut (cs := rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.conditions) (by decide) (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.heads])
    rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingIndependentNumerator.withDefinedPowers_holds_complex

/-- The sign flip leaves the numerator unchanged; the new base may be constant off its cut. -/
def rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator : CalculusRule :=
  { rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers with
    id := "integration.rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator"
    conditions := [.or (.ne (.app2 .mul (.var "d") (.var "f")) (.int 0)) (.offCutComplex (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app1 .sin (.var "e")))))] }

noncomputable def rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator_no_common_real_domain :
    rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.NoCommonRealDomain rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.heads :=
  .of_no_conditions (r := { rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers with conditions := [] }) rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator_no_common_real_domain_without_conditions rfl (by decide)

theorem rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator_holds_complex :
    rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.heads .complex := .of_off_all_cuts (by decide) <|
  OSR.FractionalPower.holdsOffAllCutsWithHeads_of_constants_off_cut (cs := rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.conditions) (by decide) (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers.heads])
    rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingIndependentNumerator.withDefinedPowers_holds_complex

end OSR.Rubi
