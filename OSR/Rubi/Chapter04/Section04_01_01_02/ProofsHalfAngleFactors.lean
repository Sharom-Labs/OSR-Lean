module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedHalfAngleFactors
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.TrigonometricRadicands
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LocallyConstantPairs
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.1.2: two integrals with the factor √(1 + cos(e + f x)) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (N : TrigLawsNearPoint I P)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts.conditions rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts.body F' [((.app2 .add (.int 1) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts.conditions F' rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts.result rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts.integrals := by
  refine L.reductionHolds_of_two_locally_constant_factors hB _ _ (by rfl) (by rfl) (by decide) (by decide) (by decide) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts] at hc hF hz hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨h1, a0, f0⟩ := hc
  obtain ⟨hA, hG, G0⟩ := hF
  have U0 := L.pow.ne_zero _ _ hz
  have hU := L.root_of_half _ _ 1 hz (by norm_num)
  have q := L.fn.sq (e + f * x)
  have b0 : b ≠ 0 := by
    rintro rfl
    exact a0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h1))
  have hG2 := L.root_sq _ hG
  have C0 : I.cos (e + f * x) ≠ 0 := fun h => G0 (by
    rw [h, mul_zero] at hG2 ⊢
    exact pow_eq_zero_iff two_ne_zero |>.1 hG2)
  have V0 : a + b * I.sin (e + f * x) ≠ 0 := fun h => C0 (by
    refine pow_eq_zero_iff two_ne_zero |>.1 (mul_left_cancel₀ (pow_ne_zero 2 b0) ?_)
    linear_combination b ^ 2 * q - h1 + (a - b * I.sin (e + f * x)) * h)
  have hU2 := L.root_sq _ hU
  have hV2 := L.root_sq _ hA
  have R1 := L.root_ne_zero hU U0
  have R2 := L.root_ne_zero hA V0
  generalize I.root (1 + I.cos (e + f * x)) 2 = X at *
  generalize I.root (a + b * I.sin (e + f * x)) 2 = Y at *
  generalize I.root (g * I.cos (e + f * x)) 2 = G at *
  generalize I.sin (e + f * x) = s at *
  generalize I.cos (e + f * x) = c at *
  have hD : (a + a * c + b * s) ^ 2 = 2 * a * ((1 + c) * (a + b * s)) := by linear_combination (c ^ 2 - 1) * h1 + b ^ 2 * q
  have k0 := mul_ne_zero (mul_ne_zero two_ne_zero a0) (mul_ne_zero U0 V0)
  have D0 : a + a * c + b * s ≠ 0 := fun h => k0 (by rw [← hD, h]; ring)
  have s1 := logarithmic_derivative_two_sqrt_div_eq_zero (U' := -s * f) (V' := b * (c * f)) (D' := a * (-s * f) + b * (c * f)) U0 V0 D0 hD
    (by linear_combination (-2 * f * s * c) * h1)
  refine ⟨⟨⟨hU, hG, G0⟩, ⟨hG, hU⟩, mul_ne_zero G0 R1⟩,
    ⟨⟨⟨⟨a0, U0, hU⟩, V0, hA⟩, D0⟩, ⟨⟨b0, U0, hU⟩, V0, hA⟩, D0⟩, ⟨s1, s1⟩, ?_⟩
  generalize hDd : a + a * c + b * s = D at *
  linear_combination (norm := (field_simp; ring)) a * Y / (D * G) * hU2 + Y / (D * G) * hDd

theorem rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts.conditions rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts.body rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts] at hc hF
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts],
    ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := env "e") (show env "f" ≠ 0 by tauto)).const_add 1).congr fun v => by slope_values [rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts]⟩

theorem rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts.heads rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts.heads]) rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigLawsNearPoint.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts]))

theorem rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionNonzeroRadicand_excluded_points_isolated (E : HeadInterpretation ℝ) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionNonzeroRadicand.conditions rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionNonzeroRadicand.body rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionNonzeroRadicand.excluded := by
  have L := InterpretationLaws.realWithHeads E
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionNonzeroRadicand] at hc
  obtain rfl := List.mem_singleton.1 he
  refine (L.fn.eventually_sin_linear_ne_zero (env "e") (f := env "f") (by tauto) t).mono fun v hv => ?_
  have q := L.fn.sq (env "e" + env "f" * v)
  refine ⟨by simp [DefinedWithPowers], fun h => hv (pow_eq_zero_iff two_ne_zero |>.1 ?_)⟩
  simp [evalWithPowers] at h
  linear_combination q + (1 - (FieldInterpretation.real.withHeadInterpretation E).cos (env "e" + env "f" * v)) * h

theorem rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionNonzeroRadicand_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionNonzeroRadicand.heads rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionNonzeroRadicand .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionNonzeroRadicand.heads], fun E _ => ⟨rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionNonzeroRadicand_excluded_points_isolated E,
    rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigLawsNearPoint.realWithHeads E) (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app2 .add (.int 1) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))] _ fun env hc x hF hp z hz => by
      obtain rfl := List.mem_singleton.1 hz
      have hp := hp _ (List.mem_singleton.2 rfl)
      slope_values [rubi04_01_01_02Rule011SqrtOfLinearInSinOverSqrtCosExpansionNonzeroRadicand] at hp ⊢
      exact .inl (lt_of_le_of_ne (by linarith [Real.neg_one_le_cos (env "e" + env "f" * x), show (FieldInterpretation.real.withHeadInterpretation E).cos (env "e" + env "f" * x) = Real.cos (env "e" + env "f" * x) from rfl]) (Ne.symm hp)))⟩⟩

theorem rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (N : TrigLawsNearPoint I P)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts.conditions rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts.body F' [((.app2 .add (.int 1) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts.conditions F' rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts.result rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts.integrals := by
  refine L.reductionHolds_of_two_locally_constant_factors_sub hB _ _ (by rfl) (by rfl) (by decide) (by decide) (by decide) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts] at hc hF hz hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨h1, a0, f0, g0⟩ := hc
  obtain ⟨hG, hA, A0⟩ := hF
  have U0 := L.pow.ne_zero _ _ hz
  have hU := L.root_of_half _ _ 1 hz (by norm_num)
  have q := L.fn.sq (e + f * x)
  have b0 : b ≠ 0 := by
    rintro rfl
    exact a0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h1))
  have hG2 := L.root_sq _ hG
  have C1 := N.cos_factor_ne_zero (a := 0) (b := g) (c := e) (d := f) (t := x) (hN.mono fun v hv => by simpa using hv.1) (by simpa using g0) (.inl f0)
  have C0 : I.cos (e + f * x) ≠ 0 := fun h => C1 (by rw [h]; ring)
  have V0 : a + b * I.sin (e + f * x) ≠ 0 := fun h => A0 (by
    have h2 := L.root_sq _ hA
    rw [h] at h2
    rw [h]
    exact pow_eq_zero_iff two_ne_zero |>.1 h2)
  have G0 : I.root (g * I.cos (e + f * x)) 2 ≠ 0 := L.root_ne_zero hG (mul_ne_zero g0 C0)
  have hU2 := L.root_sq _ hU
  have hV2 := L.root_sq _ hA
  have R1 := L.root_ne_zero hU U0
  have R2 := L.root_ne_zero hA V0
  generalize I.root (1 + I.cos (e + f * x)) 2 = X at *
  generalize I.root (a + b * I.sin (e + f * x)) 2 = Y at *
  generalize I.root (g * I.cos (e + f * x)) 2 = G at *
  generalize I.sin (e + f * x) = s at *
  generalize I.cos (e + f * x) = c at *
  have hD : (a + a * c + b * s) ^ 2 = 2 * a * ((1 + c) * (a + b * s)) := by linear_combination (c ^ 2 - 1) * h1 + b ^ 2 * q
  have k0 := mul_ne_zero (mul_ne_zero two_ne_zero a0) (mul_ne_zero U0 V0)
  have D0 : a + a * c + b * s ≠ 0 := fun h => k0 (by rw [← hD, h]; ring)
  have s1 := logarithmic_derivative_two_sqrt_div_eq_zero (U' := -s * f) (V' := b * (c * f)) (D' := a * (-s * f) + b * (c * f)) U0 V0 D0 hD
    (by linear_combination (-2 * f * s * c) * h1)
  have hE : (b + b * c + a * s) ^ 2 = 2 * a * ((1 + c) * (a + b * s)) := by
    linear_combination (c ^ 2 - 1 + s ^ 2 - (1 + c) ^ 2) * h1 + b ^ 2 * q
  have E0 : b + b * c + a * s ≠ 0 := fun h => k0 (by rw [← hE, h]; ring)
  have s2 := logarithmic_derivative_two_sqrt_div_eq_zero (U' := -s * f) (V' := b * (c * f)) (D' := b * (-s * f) + a * (c * f)) U0 V0 E0 hE
    (by linear_combination (2 * f * (s + s * c)) * h1)
  have key : (a + b * s) * (1 + c) * (b + b * c + a * s) - (a + b * s) * s * (a + a * c + b * s) =
      c * (a + a * c + b * s) * (b + b * c + a * s) := by
    refine mul_left_cancel₀ a0 ?_
    linear_combination (a + a * c + b * s) * (-(a * b) * q - s * h1) + ((a + b * s) * (1 + c) - c * (a + a * c + b * s)) * (s * h1)
  refine ⟨⟨⟨hU, hG, G0⟩, ⟨hG, hU⟩, mul_ne_zero G0 R1⟩,
    ⟨⟨⟨⟨g0, U0, hU⟩, V0, hA⟩, D0⟩, ⟨⟨g0, U0, hU⟩, V0, hA⟩, E0⟩, ⟨s1, s2⟩, ?_⟩
  generalize a + a * c + b * s = D at *
  generalize b + b * c + a * s = E at *
  linear_combination (norm := (field_simp; ring)) (g * E * X ^ 2 - g * s * D) / (G * Y * D * E) * hV2 + g * E * (a + b * s) / (G * Y * D * E) * hU2 -
    1 / (G * Y) * hG2 + g / (G * Y * D * E) * key

theorem rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts.conditions rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts.body rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts] at hc hF
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts],
    ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := env "e") (show env "f" ≠ 0 by tauto)).const_add 1).congr fun v => by slope_values [rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts]⟩

theorem rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts.heads rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts.heads]) rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigLawsNearPoint.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts]))

theorem rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionNonzeroRadicand_excluded_points_isolated (E : HeadInterpretation ℝ) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionNonzeroRadicand.conditions rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionNonzeroRadicand.body rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionNonzeroRadicand.excluded := by
  have L := InterpretationLaws.realWithHeads E
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionNonzeroRadicand] at hc
  obtain rfl := List.mem_singleton.1 he
  refine (L.fn.eventually_sin_linear_ne_zero (env "e") (f := env "f") (by tauto) t).mono fun v hv => ?_
  have q := L.fn.sq (env "e" + env "f" * v)
  refine ⟨by simp [DefinedWithPowers], fun h => hv (pow_eq_zero_iff two_ne_zero |>.1 ?_)⟩
  simp [evalWithPowers] at h
  linear_combination q + (1 - (FieldInterpretation.real.withHeadInterpretation E).cos (env "e" + env "f" * v)) * h

theorem rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionNonzeroRadicand_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionNonzeroRadicand.heads rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionNonzeroRadicand .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionNonzeroRadicand.heads], fun E _ => ⟨rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionNonzeroRadicand_excluded_points_isolated E,
    rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigLawsNearPoint.realWithHeads E) (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app2 .add (.int 1) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))] _ fun env hc x hF hp z hz => by
      obtain rfl := List.mem_singleton.1 hz
      have hp := hp _ (List.mem_singleton.2 rfl)
      slope_values [rubi04_01_01_02Rule018SqrtCosOverSqrtOfLinearInSinExpansionNonzeroRadicand] at hp ⊢
      exact .inl (lt_of_le_of_ne (by linarith [Real.neg_one_le_cos (env "e" + env "f" * x), show (FieldInterpretation.real.withHeadInterpretation E).cos (env "e" + env "f" * x) = Real.cos (env "e" + env "f" * x) from rfl]) (Ne.symm hp)))⟩⟩

end OSR.Rubi
