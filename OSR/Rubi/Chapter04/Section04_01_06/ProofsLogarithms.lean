module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedLogarithms
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocallyConstantSums
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # Rubi section 4.1.6: logarithms, for ℝ and off the branch cut for ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAbsoluteValueForm.heads rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAbsoluteValueForm.heads], fun E hE => ?_⟩
  intro env hcs t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAbsoluteValueForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two, withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "C" = C at *
  have hp : HasDerivAt (fun v => d + e * v) e t :=
    (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
  have hu : HasDerivAt (fun v => a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v)) (b * (-Real.sin (d + e * t) * e) + c * (Real.cos (d + e * t) * e)) t :=
    (((((Real.hasDerivAt_cos _).comp t hp).const_mul b).const_add a).add
      (((Real.hasDerivAt_sin _).comp t hp).const_mul c))
  have h0 : ∀ᶠ v in 𝓝 t, a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v) ≠ 0 := hF.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  have h1 := h0.self_of_nhds
  have hl := hu.log h0.self_of_nhds
  obtain ⟨hs, he⟩ := hcs
  have hs' : b ^ 2 + c ^ 2 ≠ 0 := hs
  refine ⟨hF, fun Φ hΦ => ⟨⟨⟨.inl ⟨he, hs⟩, h0.mono fun v hv => abs_pos.2 hv, .inl ⟨he, hs⟩⟩, .inl hs⟩, ?_⟩⟩
  have hΦ' : HasDerivAt (Φ "I1") (a + b * Real.cos (d + e * t) + c * Real.sin (d + e * t))⁻¹ t := hΦ
  refine ((((hp.const_mul (c * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))).add
    (hl.const_mul (-(b * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))))).add
    (hΦ'.const_mul ((A * (b ^ 2 + c ^ 2) + -(a * c * C)) * (b ^ 2 + c ^ 2)⁻¹))).congr_of_eventuallyEq
      (.of_forall fun v => ?_)).congr_deriv ?_
  · change c * C * (d + e * v) * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) + -(b * C * Real.log |a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v)| * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) +
      (A * (b ^ 2 + c ^ 2) + -(a * c * C)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v = c * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) * (d + e * v) +
        -(b * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) * Real.log (a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v)) +
      (A * (b ^ 2 + c ^ 2) + -(a * c * C)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v
    rw [Real.log_abs]
    ring
  · change _ = (A + C * Real.sin (d + e * t)) * (a + b * Real.cos (d + e * t) + c * Real.sin (d + e * t))⁻¹
    generalize Real.sin (d + e * t) = S at *
    generalize Real.cos (d + e * t) = K' at *
    field_simp
    ring

theorem rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts.conditions rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts.body rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := PowerDerivativeLaws.complexWithHeads E
  have he := ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts])
  have hs : env "b" ^ 2 + env "c" ^ 2 ≠ 0 := by
    have h := hcs _ (List.mem_of_getElem? (i := 0) rfl)
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] using h
  have hbc : env "b" ≠ 0 ∨ env "c" ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (by rw [h.1, h.2]; ring)
  exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers],
    (hasNonzeroDerivativeNear_cosine_add_sine (E := E) (t := t) (b := env "a") (d := env "d") hbc he).congr fun v => by simp [evalWithPowers]⟩

theorem rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts.heads rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change ReductionHoldsForAllExponents _ _ "x" rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts.body rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts.offCutComplex)
    rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts.result rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  have fc := TrigAndExpLaws.complexWithHeads E
  simp [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "C" = C at *
  have hp : HasDerivAt (fun v => d + e * v) e t :=
    (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
  have hu : HasDerivAt (fun v => a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) (b * (-Complex.sin (d + e * t) * e) + c * (Complex.cos (d + e * t) * e)) t :=
    (((((Complex.hasDerivAt_cos _).comp t hp).const_mul b).const_add a).add
      (((Complex.hasDerivAt_sin _).comp t hp).const_mul c))
  have h0 : ∀ᶠ v in 𝓝 t, a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v) ≠ 0 := hF.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  have h1 := h0.self_of_nhds
  have hl := hu.clog hC.self_of_nhds
  obtain ⟨hs, he⟩ := hcs
  have hs' : b ^ 2 + c ^ 2 ≠ 0 := hs
  refine ⟨hF, fun Φ hΦ => ⟨⟨⟨.inl ⟨he, hs⟩, hC.mono fun v hv => Complex.slitPlane_ne_zero hv, .inl ⟨he, hs⟩⟩, .inl hs⟩, ?_⟩⟩
  have hΦ' : HasDerivAt (Φ "I1") (a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t))⁻¹ t := hΦ
  refine ((((hp.const_mul (c * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))).add
    (hl.const_mul (-(b * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))))).add
    (hΦ'.const_mul ((A * (b ^ 2 + c ^ 2) + -(a * c * C)) * (b ^ 2 + c ^ 2)⁻¹))).congr_of_eventuallyEq
      (.of_forall fun v => ?_)).congr_deriv ?_
  · change c * C * (d + e * v) * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) + -(b * C * Complex.log (a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) +
      (A * (b ^ 2 + c ^ 2) + -(a * c * C)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v = c * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) * (d + e * v) +
        -(b * C * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) * Complex.log (a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) +
      (A * (b ^ 2 + c ^ 2) + -(a * c * C)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v
    ring
  · change _ = (A + C * Complex.sin (d + e * t)) * (a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t))⁻¹
    generalize Complex.sin (d + e * t) = S at *
    generalize Complex.cos (d + e * t) = K' at *
    field_simp
    ring

theorem rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAbsoluteValueForm.heads rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAbsoluteValueForm.heads], fun E hE => ?_⟩
  intro env hcs t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAbsoluteValueForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two, withHeadInterpretation_abs, withHeadInterpretation_abs_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B at *
  have hp : HasDerivAt (fun v => d + e * v) e t :=
    (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
  have hu : HasDerivAt (fun v => a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v)) (b * (-Real.sin (d + e * t) * e) + c * (Real.cos (d + e * t) * e)) t :=
    (((((Real.hasDerivAt_cos _).comp t hp).const_mul b).const_add a).add
      (((Real.hasDerivAt_sin _).comp t hp).const_mul c))
  have h0 : ∀ᶠ v in 𝓝 t, a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v) ≠ 0 := hF.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  have h1 := h0.self_of_nhds
  have hl := hu.log h0.self_of_nhds
  obtain ⟨hs, he⟩ := hcs
  have hs' : b ^ 2 + c ^ 2 ≠ 0 := hs
  refine ⟨hF, fun Φ hΦ => ⟨⟨⟨.inl ⟨he, hs⟩, h0.mono fun v hv => abs_pos.2 hv, .inl ⟨he, hs⟩⟩, .inl hs⟩, ?_⟩⟩
  have hΦ' : HasDerivAt (Φ "I1") (a + b * Real.cos (d + e * t) + c * Real.sin (d + e * t))⁻¹ t := hΦ
  refine ((((hp.const_mul (b * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))).add
    (hl.const_mul ((c * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))))).add
    (hΦ'.const_mul ((A * (b ^ 2 + c ^ 2) + -(a * b * B)) * (b ^ 2 + c ^ 2)⁻¹))).congr_of_eventuallyEq
      (.of_forall fun v => ?_)).congr_deriv ?_
  · change b * B * (d + e * v) * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) + (c * B * Real.log |a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v)| * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) +
      (A * (b ^ 2 + c ^ 2) + -(a * b * B)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v = b * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) * (d + e * v) +
        (c * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) * Real.log (a + b * Real.cos (d + e * v) + c * Real.sin (d + e * v)) +
      (A * (b ^ 2 + c ^ 2) + -(a * b * B)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v
    rw [Real.log_abs]
    ring
  · change _ = (A + B * Real.cos (d + e * t)) * (a + b * Real.cos (d + e * t) + c * Real.sin (d + e * t))⁻¹
    generalize Real.sin (d + e * t) = S at *
    generalize Real.cos (d + e * t) = K' at *
    field_simp
    ring

theorem rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts.conditions rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts.body rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := PowerDerivativeLaws.complexWithHeads E
  have he := ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts])
  have hs : env "b" ^ 2 + env "c" ^ 2 ≠ 0 := by
    have h := hcs _ (List.mem_of_getElem? (i := 0) rfl)
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] using h
  have hbc : env "b" ≠ 0 ∨ env "c" ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (by rw [h.1, h.2]; ring)
  exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers],
    (hasNonzeroDerivativeNear_cosine_add_sine (E := E) (t := t) (b := env "a") (d := env "d") hbc he).congr fun v => by simp [evalWithPowers]⟩

theorem rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts.heads rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change ReductionHoldsForAllExponents _ _ "x" rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts.body rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts.offCutComplex)
    rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts.result rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts.integrals
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  have fc := TrigAndExpLaws.complexWithHeads E
  simp [rubi04_01_06Rule029LinearInCosOverLinearInCosAndSinReductionAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, assignmentWithIntegralValues, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B at *
  have hp : HasDerivAt (fun v => d + e * v) e t :=
    (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
  have hu : HasDerivAt (fun v => a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) (b * (-Complex.sin (d + e * t) * e) + c * (Complex.cos (d + e * t) * e)) t :=
    (((((Complex.hasDerivAt_cos _).comp t hp).const_mul b).const_add a).add
      (((Complex.hasDerivAt_sin _).comp t hp).const_mul c))
  have h0 : ∀ᶠ v in 𝓝 t, a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v) ≠ 0 := hF.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  have h1 := h0.self_of_nhds
  have hl := hu.clog hC.self_of_nhds
  obtain ⟨hs, he⟩ := hcs
  have hs' : b ^ 2 + c ^ 2 ≠ 0 := hs
  refine ⟨hF, fun Φ hΦ => ⟨⟨⟨.inl ⟨he, hs⟩, hC.mono fun v hv => Complex.slitPlane_ne_zero hv, .inl ⟨he, hs⟩⟩, .inl hs⟩, ?_⟩⟩
  have hΦ' : HasDerivAt (Φ "I1") (a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t))⁻¹ t := hΦ
  refine ((((hp.const_mul (b * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))).add
    (hl.const_mul ((c * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹))))).add
    (hΦ'.const_mul ((A * (b ^ 2 + c ^ 2) + -(a * b * B)) * (b ^ 2 + c ^ 2)⁻¹))).congr_of_eventuallyEq
      (.of_forall fun v => ?_)).congr_deriv ?_
  · change b * B * (d + e * v) * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) + (c * B * Complex.log (a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) +
      (A * (b ^ 2 + c ^ 2) + -(a * b * B)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v = b * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹) * (d + e * v) +
        (c * B * ((b ^ 2 + c ^ 2)⁻¹ * e⁻¹)) * Complex.log (a + b * Complex.cos (d + e * v) + c * Complex.sin (d + e * v)) +
      (A * (b ^ 2 + c ^ 2) + -(a * b * B)) * (b ^ 2 + c ^ 2)⁻¹ * Φ "I1" v
    ring
  · change _ = (A + B * Complex.cos (d + e * t)) * (a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t))⁻¹
    generalize Complex.sin (d + e * t) = S at *
    generalize Complex.cos (d + e * t) = K' at *
    field_simp
    ring

end OSR.Rubi
