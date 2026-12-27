module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules018To033OfTwoPowersOfSinOrCos
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_04.Lemmas
import OSR.Rubi.Chapter04.Section04_07_04.Lemmas.DoubleAnglePowers
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_complex_neg_three
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion_holds_real_integer_exponents : rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.Holds .real := by
  intro env guards t source
  have h1 := guards _ (show rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.conditions[0]! ∈ rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.conditions by simp [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion])
  have h2 := guards _ (show rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.conditions[1]! ∈ rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.conditions by simp [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion])
  norm_num [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real] at h1 h2
  have ang := Section04_07_04.linear_eq_two_mul_linear (t:=t) h2.1 h1 h2.2
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      norm_num [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion, Defined, eval, FieldInterpretation.real] at hv ⊢ <;> exact hv
  · intro Φ hΦ
    have d1 := hΦ _ (show rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.integrals[0]! ∈ rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.integrals by simp [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion])
    have d2 := hΦ _ (show rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.integrals[1]! ∈ rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.integrals by simp [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion])
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion,Defined,eval,FieldInterpretation.real]
    · norm_num [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion,eval,FieldInterpretation.real,assignmentWithIntegralValues] at d1 d2 ⊢
      have doubled : Real.cos (env "c" + env "d"*t) = 2*(Real.cos (env "a" + env "b"*t))^2-1 := by rw [ang,Real.cos_two_mul]
      rw [doubled] at d2
      have eq := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
      convert (d1.const_mul (1/4)).add ((d2.const_mul (1/4)).neg) using 1
      all_goals first
        | (solve | ring)
        | cases hp : intValue? (env "p") with
          | none => simp [hp] <;> ring
          | some p =>
            try simp only [hp]
            linear_combination (env "g" * Real.sin (env "c" + env "d" * t)) ^ p * (Real.cos (env "a" + env "b" * t))^2 * eq

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 4.7.4 #28, with absolute values -/
def rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm : CalculusRule :=
  { rubi04_07_04Rule030CosPowerTimesSinPowerRewriting with
    id := "integration.rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm"
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p")) (.pow (.app1 .abs (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p"))) (.int (-1)))) (.var "I1"))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app1 .abs (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p"))) (.pow (.app1 .abs (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p"))))]
    description := "RUBI 4.7.4 #28, with absolute values" }

/-- The heads `rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm.heads : List HeadSemantics := []

theorem rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm.heads rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  simp only [rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm] at hc h0 ⊢
  slope_values [rubi04_07_04Rule030CosPowerTimesSinPowerRewriting] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env "m" = m, env "p" = p at *
  have h1 : b * c + -1 * a * d = 0 := hc.1
  have b0 : b ≠ 0 := hc.2.1.1
  have h2 : d * b⁻¹ = 2 := hc.2.1.2
  have hd : d = 2 * b := by field_simp at h2; linear_combination h2
  have hs : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).sin (c + d * x) = 2 * (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x) := fun x => by
    rw [← L.fn.sin_two]
    congr 1
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1 + (a + b * x) * hd
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  simp only [hs, abs_pos, ne_eq, abs_eq_zero, true_and, and_true] at h0 ⊢
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => g * (2 * (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x))) (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x)) (κ := 2 * g) (p := p) (t := t)
    (cS.mul cC) (.of_forall fun x => by beta_reduce; ring) (by tauto)
  refine ⟨K * (|e| ^ p)⁻¹, hK.mono fun x ⟨w0, hscale⟩ hF => ?_⟩
  beta_reduce at w0 hscale
  have s0 := left_ne_zero_of_mul w0
  have c0 := right_ne_zero_of_mul w0
  have e0 : e ≠ 0 := by
    rintro rfl
    simp at hF
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x) = C at *
  have s1 := abs_rpow_ne s0 p; have c1 := abs_rpow_ne c0 p; have e1 := abs_rpow_ne e0 p
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mul_eq_zero, two_ne_zero, abs_mul_rpow, s0, c0, s1, c1, e0, e1, or_false, not_false_eq_true, true_or, and_true, true_and]
    tauto
  · simp only [mul_eq_zero, two_ne_zero, abs_mul_rpow, s0, c0, s1, c1, e0, e1, or_false, not_false_eq_true, true_or, and_true, true_and]
    tauto
  · rw [hscale]
    simp only [abs_mul_rpow]
    field_simp <;> ring
  · rw [hscale]
    simp only [abs_mul_rpow]
    field_simp <;> ring

/-- RUBI 4.7.4 #29, with absolute values -/
def rubi04_07_04Rule031TwoSinPowersRewritingRealForm : CalculusRule :=
  { rubi04_07_04Rule031TwoSinPowersRewriting with
    id := "integration.rubi04_07_04Rule031TwoSinPowersRewritingRealForm"
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.pow (.app1 .abs (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p"))) (.int (-1)))) (.var "I1"))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.pow (.app1 .abs (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p"))))]
    description := "RUBI 4.7.4 #29, with absolute values" }

/-- The heads `rubi04_07_04Rule031TwoSinPowersRewritingRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_04Rule031TwoSinPowersRewritingRealForm.heads : List HeadSemantics := []

theorem rubi04_07_04Rule031TwoSinPowersRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule031TwoSinPowersRewritingRealForm.heads rubi04_07_04Rule031TwoSinPowersRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_04Rule031TwoSinPowersRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  simp only [rubi04_07_04Rule031TwoSinPowersRewritingRealForm] at hc h0 ⊢
  slope_values [rubi04_07_04Rule031TwoSinPowersRewriting] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
  have h1 : b * c + -1 * a * d = 0 := hc.1
  have b0 : b ≠ 0 := hc.2.1.1
  have h2 : d * b⁻¹ = 2 := hc.2.1.2
  have hd : d = 2 * b := by field_simp at h2; linear_combination h2
  have hs : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).sin (c + d * x) = 2 * (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x) := fun x => by
    rw [← L.fn.sin_two]
    congr 1
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1 + (a + b * x) * hd
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  simp only [hs, abs_pos, ne_eq, abs_eq_zero, true_and, and_true] at h0 ⊢
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => g * (2 * (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x))) (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x)) (κ := 2 * g) (p := p) (t := t)
    (cS.mul cC) (.of_forall fun x => by beta_reduce; ring) (by tauto)
  refine ⟨K * (|f| ^ p)⁻¹, hK.mono fun x ⟨w0, hscale⟩ hF => ?_⟩
  beta_reduce at w0 hscale
  have s0 := left_ne_zero_of_mul w0
  have c0 := right_ne_zero_of_mul w0
  have f0 : f ≠ 0 := by
    rintro rfl
    simp at hF
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x) = C at *
  have s1 := abs_rpow_ne s0 p; have c1 := abs_rpow_ne c0 p; have f1 := abs_rpow_ne f0 p
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mul_eq_zero, two_ne_zero, abs_mul_rpow, s0, c0, s1, c1, f0, f1, or_false, not_false_eq_true, true_or, and_true, true_and]
    tauto
  · simp only [mul_eq_zero, two_ne_zero, abs_mul_rpow, s0, c0, s1, c1, f0, f1, or_false, not_false_eq_true, true_or, and_true, true_and]
    tauto
  · rw [hscale]
    simp only [abs_mul_rpow]
    field_simp <;> ring
  · rw [hscale]
    simp only [abs_mul_rpow]
    field_simp <;> ring

/-- RUBI 4.7.4 #28, off the branch cuts of the new bases -/
def rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_07_04Rule030CosPowerTimesSinPowerRewriting with
    id := "integration.rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts"
    offCutComplex := [(.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
    description := "Double-angle rewriting off the cuts of the extracted powers" }

/-- The heads `rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.conditions rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "p")), ((.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))), (.var "p"))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.result rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  slope_values [rubi04_07_04Rule030CosPowerTimesSinPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env "m" = m, env "p" = p at *
  have hG := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hF.2)
  have hC := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hz.1)
  have hS := L.pow.ne_zero _ _ hz.2
  have hl := double_angle_logarithmic_derivative hc.1 hc.2.1.1 hc.2.1.2 hS hC.2
  refine ⟨⟨complex_power_defined_add hF.1 hz.1, hz.2⟩, ⟨⟨hG, hF.2⟩, ⟨hC, hz.1⟩, hS, hz.2⟩, ?_, ?_⟩
  · rw [hl]; ring
  · let U := e * (FieldInterpretation.complex.withHeadInterpretation E).cos (a + b * x)
    let V := (FieldInterpretation.complex.withHeadInterpretation E).sin (a + b * x)
    let W := g * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * x)
    have hU : U ≠ 0 := mul_ne_zero hC.1 hC.2
    change W ^ p * (U ^ p * V ^ p)⁻¹ * (U ^ (m + p) * V ^ p) = U ^ m * W ^ p
    simp only [Complex.cpow_add _ _ hU]
    have hV : V ≠ 0 := hS
    field_simp [Complex.cpow_ne_zero_iff, hU, hV]

theorem rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.conditions rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.body rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  have L := InterpretationLaws.complexWithHeads E
  replace hcs := L.allConditionsHold_of_conditions_with_heads hcs
  simp only [rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts] at hcs
  slope_values [rubi04_07_04Rule030CosPowerTimesSinPowerRewriting] at hcs
  simp only [rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  have b0 : env "b" ≠ 0 := by tauto
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := env "a") (b := env "b") b0).const_mul (c := env "e") (by tauto)).congr fun v => by
      slope_values [evalWithPowers]⟩
  · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], (hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "a") (b := env "b") b0).congr fun v => by
      slope_values [evalWithPowers]⟩

theorem rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.heads rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts_holds_of_laws E (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts]))

/-- RUBI 4.7.4 #29, off the branch cuts of the new bases -/
def rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_07_04Rule031TwoSinPowersRewriting with
    id := "integration.rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts"
    offCutComplex := [(.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))), (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
    description := "Double-angle rewriting off the cuts of the extracted powers" }

/-- The heads `rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.conditions rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.body F'
      [((.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))), (.var "p")), ((.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.conditions F' rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.result rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts] at hc hF hz ⊢
  slope_values [rubi04_07_04Rule031TwoSinPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
  have hG := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hF.2)
  have hC := L.pow.ne_zero _ _ hz.1
  have hS := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hz.2)
  have hl := double_angle_logarithmic_derivative hc.1 hc.2.1.1 hc.2.1.2 hS.2 hC
  refine ⟨⟨hz.1, complex_power_defined_add hF.1 hz.2⟩, ⟨⟨hG, hF.2⟩, ⟨hC, hz.1⟩, hS, hz.2⟩, ?_, ?_⟩
  · rw [hl]; ring
  · let U := (FieldInterpretation.complex.withHeadInterpretation E).cos (a + b * x)
    let V := f * (FieldInterpretation.complex.withHeadInterpretation E).sin (a + b * x)
    let W := g * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * x)
    have hV : V ≠ 0 := mul_ne_zero hS.1 hS.2
    change W ^ p * (U ^ p * V ^ p)⁻¹ * (U ^ p * V ^ (n + p)) = V ^ n * W ^ p
    simp only [Complex.cpow_add _ _ hV]
    have hU : U ≠ 0 := hC
    field_simp [Complex.cpow_ne_zero_iff, hU, hV]

theorem rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.conditions rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.body rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  have L := InterpretationLaws.complexWithHeads E
  replace hcs := L.allConditionsHold_of_conditions_with_heads hcs
  simp only [rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts] at hcs
  slope_values [rubi04_07_04Rule031TwoSinPowersRewriting] at hcs
  simp only [rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  have b0 : env "b" ≠ 0 := by tauto
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], (hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := env "a") (b := env "b") b0).congr fun v => by
      slope_values [evalWithPowers]⟩
  · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "a") (b := env "b") b0).const_mul (c := env "f") (by tauto)).congr fun v => by
      slope_values [evalWithPowers]⟩

theorem rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.heads rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.heads]) rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts_holds_of_laws E (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts]))

end OSR.Rubi
