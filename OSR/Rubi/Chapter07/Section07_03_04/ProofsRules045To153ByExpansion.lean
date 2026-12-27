module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules045To056WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules128To149WithLogarithmsAndGeneralForms
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules150To161WithLogarithmsOfQuadraticBinomialAndX
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: the inverse function as two logarithms, and sums, for every value of the parameters -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.conditions rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.body rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.result rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01] at hc ht ⊢
  read_rule at hc ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + 1 * (env "c" * t) = 1 + (env "c" * t) := by ring
  have s2 : 1 + -1 * (env "c" * t) = 1 + -(env "c" * t) := by ring
  have s3 : 1 + -1 * 1 * (env "c" * t) = 1 + -(env "c" * t) := by ring
  have s4 : 1 + -1 * env "c" * t = 1 + -(env "c" * t) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  simp only [s1, s2, s3, s4, e]
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.heads rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.heads rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

theorem rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion.conditions rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion.body rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion.result rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion] at hc ht ⊢
  read_rule at hc ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + 1 * (env "c" * t) = 1 + (env "c" * t) := by ring
  have s2 : 1 + -1 * (env "c" * t) = 1 + -(env "c" * t) := by ring
  have s3 : 1 + -1 * 1 * (env "c" * t) = 1 + -(env "c" * t) := by ring
  have s4 : 1 + -1 * env "c" * t = 1 + -(env "c" * t) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  simp only [s1, s2, s3, s4, e]
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion.heads rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion.heads], fun E _ => rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion.heads rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion.heads], fun E _ => rubi07_03_04Rule045ArctanhOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

theorem rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion.conditions rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion.body rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion.result rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion] at hc ht ⊢
  read_rule at hc ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh ((env "c" * t)⁻¹) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + 1 * ((env "c" * t)⁻¹) = 1 + ((env "c" * t)⁻¹) := by ring
  have s2 : 1 + -1 * ((env "c" * t)⁻¹) = 1 + -((env "c" * t)⁻¹) := by ring
  have s3 : 1 + -1 * 1 * ((env "c" * t)⁻¹) = 1 + -((env "c" * t)⁻¹) := by ring
  have s4 : 1 + -1 * (env "c" * t)⁻¹ = 1 + -((env "c" * t)⁻¹) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  simp only [s1, s2, s3, s4, e]
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion.heads rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion.heads], fun E _ => rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion.heads rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion.heads], fun E _ => rubi07_03_04Rule046ArccothOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

theorem rubi07_03_04Rule140ArctanhOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule140ArctanhOverBinomialExpansion.conditions rubi07_03_04Rule140ArctanhOverBinomialExpansion.body rubi07_03_04Rule140ArctanhOverBinomialExpansion.result rubi07_03_04Rule140ArctanhOverBinomialExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule140ArctanhOverBinomialExpansion] at hc ht ⊢
  read_rule at hc ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh (env "a" * t) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + 1 * (env "a" * t) = 1 + (env "a" * t) := by ring
  have s2 : 1 + -1 * (env "a" * t) = 1 + -(env "a" * t) := by ring
  have s3 : 1 + -1 * 1 * (env "a" * t) = 1 + -(env "a" * t) := by ring
  have s4 : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  simp only [s1, s2, s3, s4, e]
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rubi07_03_04Rule140ArctanhOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule140ArctanhOverBinomialExpansion.heads rubi07_03_04Rule140ArctanhOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule140ArctanhOverBinomialExpansion.heads], fun E _ => rubi07_03_04Rule140ArctanhOverBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule140ArctanhOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule140ArctanhOverBinomialExpansion.heads rubi07_03_04Rule140ArctanhOverBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule140ArctanhOverBinomialExpansion.heads], fun E _ => rubi07_03_04Rule140ArctanhOverBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

theorem rubi07_03_04Rule141ArccothOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule141ArccothOverBinomialExpansion.conditions rubi07_03_04Rule141ArccothOverBinomialExpansion.body rubi07_03_04Rule141ArccothOverBinomialExpansion.result rubi07_03_04Rule141ArccothOverBinomialExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule141ArccothOverBinomialExpansion] at hc ht ⊢
  read_rule at hc ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh ((env "a" * t)⁻¹) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + 1 * ((env "a" * t)⁻¹) = 1 + ((env "a" * t)⁻¹) := by ring
  have s2 : 1 + -1 * ((env "a" * t)⁻¹) = 1 + -((env "a" * t)⁻¹) := by ring
  have s3 : 1 + -1 * 1 * ((env "a" * t)⁻¹) = 1 + -((env "a" * t)⁻¹) := by ring
  have s4 : 1 + -1 * (env "a" * t)⁻¹ = 1 + -((env "a" * t)⁻¹) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  simp only [s1, s2, s3, s4, e]
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rubi07_03_04Rule141ArccothOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule141ArccothOverBinomialExpansion.heads rubi07_03_04Rule141ArccothOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule141ArccothOverBinomialExpansion.heads], fun E _ => rubi07_03_04Rule141ArccothOverBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule141ArccothOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule141ArccothOverBinomialExpansion.heads rubi07_03_04Rule141ArccothOverBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule141ArccothOverBinomialExpansion.heads], fun E _ => rubi07_03_04Rule141ArccothOverBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

theorem rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01_holds_of_laws_inverseFunctionValueLaws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01.conditions rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01.body rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01.result rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01] at hc ht ⊢
  read_rule at hc ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh (env "c" * P.pow t (env "n")) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + 1 * (env "c" * P.pow t (env "n")) = 1 + (env "c" * P.pow t (env "n")) := by ring
  have s2 : 1 + -1 * (env "c" * P.pow t (env "n")) = 1 + -(env "c" * P.pow t (env "n")) := by ring
  have s3 : 1 + -1 * 1 * (env "c" * P.pow t (env "n")) = 1 + -(env "c" * P.pow t (env "n")) := by ring
  have s4 : 1 + -1 * env "c" * P.pow t (env "n") = 1 + -(env "c" * P.pow t (env "n")) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  simp only [s1, s2, s3, s4, e]
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01.heads rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01_holds_of_laws_inverseFunctionValueLaws (InterpretationLaws.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01.heads rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansionCopyFrom07_03_01_holds_of_laws_inverseFunctionValueLaws (InterpretationLaws.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

theorem rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion.conditions rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion.body rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion.result rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion] at hc ht ⊢
  read_rule at hc ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh (env "c" * P.pow t (env "n")) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + 1 * (env "c" * P.pow t (env "n")) = 1 + (env "c" * P.pow t (env "n")) := by ring
  have s2 : 1 + -1 * (env "c" * P.pow t (env "n")) = 1 + -(env "c" * P.pow t (env "n")) := by ring
  have s3 : 1 + -1 * 1 * (env "c" * P.pow t (env "n")) = 1 + -(env "c" * P.pow t (env "n")) := by ring
  have s4 : 1 + -1 * env "c" * P.pow t (env "n") = 1 + -(env "c" * P.pow t (env "n")) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  simp only [s1, s2, s3, s4, e]
  refine ⟨by tauto, by tauto, ?_⟩
  ring

theorem rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion.heads rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion.heads], fun E _ => rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion.heads rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion.heads], fun E _ => rubi07_03_04Rule142LogOfXPowerTimesArctanhOfXPowerOverXExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

theorem rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01.conditions rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01.body rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01.result rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01] at hc ht ⊢
  read_rule at hc ht ⊢
  refine ⟨fun _ => 0, fun _ => env "a", fun _ => env "b", 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  ring

theorem rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01.heads rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01.heads rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion.conditions rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion.body rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion.result rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion] at hc ht ⊢
  read_rule at hc ht ⊢
  refine ⟨fun _ => 0, fun _ => env "a", fun _ => env "b", 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  ring

theorem rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion.heads rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion.heads], fun E _ => rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion.heads rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion.heads], fun E _ => rubi07_03_04Rule048LinearInArccothOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.conditions rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.body rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.result rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01] at hc ht ⊢
  read_rule at hc ht ⊢
  refine ⟨fun _ => 0, fun _ => env "a", fun _ => env "b", 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  ring

theorem rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.heads rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.heads rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.conditions rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.body rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.result rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion] at hc ht ⊢
  read_rule at hc ht ⊢
  refine ⟨fun _ => 0, fun _ => env "a", fun _ => env "b", 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  ring

theorem rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.heads rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.heads], fun E _ => rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.heads rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.heads], fun E _ => rubi07_03_04Rule151LogOfQuadraticBinomialTimesLinearInArccothOverXExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.conditions rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.body rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.result rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01] at hc ht ⊢
  read_rule at hc ht ⊢
  refine ⟨fun _ => 0, fun _ => env "d", fun _ => env "e", 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  ring

theorem rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.heads rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.heads rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.conditions rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.body rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.result rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion] at hc ht ⊢
  read_rule at hc ht ⊢
  refine ⟨fun _ => 0, fun _ => env "d", fun _ => env "e", 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  ring

theorem rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.heads rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.heads], fun E _ => rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.heads rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion.heads], fun E _ => rubi07_03_04Rule153LinearInLogOfQuadraticBinomialTimesLinearInArccothOverXExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
