module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules001To011OfExpOfArctanhTimesPowersOfLinear
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules013To037OfExpOfArctanhTimesPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules041To047OfExpOfArctanhOfLinear
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: `exp(n arctanh(w))` as powers of `1 + w` and `1 - w`

`exp(n arctanh(w)) = (1 + w)^(n/2)/(1 - w)^(n/2)` wherever `arctanh(w)` has a value (`conjugatePowers_arctanh`), for every `n`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_06Rule001ExpOfArctanhRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule001ExpOfArctanhRewriting.conditions rubi07_03_06Rule001ExpOfArctanhRewriting.body rubi07_03_06Rule001ExpOfArctanhRewriting.result rubi07_03_06Rule001ExpOfArctanhRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule001ExpOfArctanhRewriting, exponentialOfNTimesArctanhOfAx, powerOfOnePlusAxToHalfOfNPlusOne, reciprocalExpression, powerOfOneMinusAxTimesSqrtOfOneMinusASquaredXSquared, aTimesX, Toolkit.integerOne, Toolkit.integerNegativeOne, integerTwo, halfOfNMinusOne, halfOfNPlusOne, variableN, variableA, Toolkit.variableX, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  have hs := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  have e1 := C.root L (k := env "n" * 2⁻¹) (r := (env "n" + 1) * 2⁻¹) (s := (env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · linear_combination -e1

theorem rubi07_03_06Rule001ExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule001ExpOfArctanhRewriting.heads rubi07_03_06Rule001ExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule001ExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule001ExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule001ExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule001ExpOfArctanhRewriting.heads rubi07_03_06Rule001ExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule001ExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule001ExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting, exponentialOfNTimesArctanhOfAx, powerOfOnePlusAxToHalfOfNPlusOne, reciprocalExpression, powerOfOneMinusAxTimesSqrtOfOneMinusASquaredXSquared, aTimesX, Toolkit.integerOne, Toolkit.integerNegativeOne, integerTwo, halfOfNMinusOne, halfOfNPlusOne, variableN, variableA, Toolkit.variableX, Section07_03_06.powerMOfCTimesX, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  have e1 := C.root L (k := env "n" * 2⁻¹) (r := (env "n" + 1) * 2⁻¹) (s := (env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · linear_combination -P.pow (env "c" * t) (env "m") * e1

theorem rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule002XPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule003ExpOfArctanhRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule003ExpOfArctanhRewriting.conditions rubi07_03_06Rule003ExpOfArctanhRewriting.body rubi07_03_06Rule003ExpOfArctanhRewriting.result rubi07_03_06Rule003ExpOfArctanhRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule003ExpOfArctanhRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  have hs := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

theorem rubi07_03_06Rule003ExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule003ExpOfArctanhRewriting.heads rubi07_03_06Rule003ExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule003ExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule003ExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule003ExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule003ExpOfArctanhRewriting.heads rubi07_03_06Rule003ExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule003ExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule003ExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

theorem rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule004XPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hU, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  obtain ⟨hd, hp⟩ := hc
  have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by rw [h] at hd ⊢; linear_combination t ^ 2 * hd)
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow J (U := env "c" + env "d" * t ^ 2) (V := 1 + -(env "a" * t) ^ 2) hp hc0
    (by linear_combination t ^ 2 * hd) hU
  have e1 := C.pow_product_mul_quotient_eq_mul_left_pow L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + -1 * env "n" * 2⁻¹) (s := env "n")
    (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -P.pow (env "c") (env "p") * e1

theorem rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule016QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hU, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  obtain ⟨hd, hp⟩ := hc
  have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by rw [h] at hd ⊢; linear_combination t ^ 2 * hd)
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow J (U := env "c" + env "d" * t ^ 2) (V := 1 + -(env "a" * t) ^ 2) hp hc0
    (by linear_combination t ^ 2 * hd) hU
  have e1 := C.pow_product_mul_quotient_eq_div_right_pow L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "n")
    (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -P.pow (env "c") (env "p") * e1

theorem rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule017QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hU, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  obtain ⟨hd, hp⟩ := hc
  have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by rw [h] at hd ⊢; linear_combination t ^ 2 * hd)
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow J (U := env "c" + env "d" * t ^ 2) (V := 1 + -(env "a" * t) ^ 2) hp hc0
    (by linear_combination t ^ 2 * hd) hU
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "p" + -1 * env "n" * 2⁻¹)
    (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -P.pow (env "c") (env "p") * e1

theorem rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule018QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  obtain ⟨hd, hp⟩ := hc
  have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by rw [h] at hd ⊢; linear_combination t ^ 2 * hd)
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow J (U := env "c" + env "d" * t ^ 2) (V := 1 + -(env "a" * t) ^ 2) hp hc0
    (by linear_combination t ^ 2 * hd) hU
  have e1 := C.pow_product_mul_quotient_eq_mul_left_pow L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + -1 * env "n" * 2⁻¹) (s := env "n")
    (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -P.pow (env "c") (env "p") * P.pow t (env "m") * e1

theorem rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule027XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  obtain ⟨hd, hp⟩ := hc
  have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by rw [h] at hd ⊢; linear_combination t ^ 2 * hd)
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow J (U := env "c" + env "d" * t ^ 2) (V := 1 + -(env "a" * t) ^ 2) hp hc0
    (by linear_combination t ^ 2 * hd) hU
  have e1 := C.pow_product_mul_quotient_eq_div_right_pow L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "n")
    (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -P.pow (env "c") (env "p") * P.pow t (env "m") * e1

theorem rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule028XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  obtain ⟨hd, hp⟩ := hc
  have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by rw [h] at hd ⊢; linear_combination t ^ 2 * hd)
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow J (U := env "c" + env "d" * t ^ 2) (V := 1 + -(env "a" * t) ^ 2) hp hc0
    (by linear_combination t ^ 2 * hd) hU
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "p" + -1 * env "n" * 2⁻¹)
    (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -P.pow (env "c") (env "p") * P.pow t (env "m") * e1

theorem rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule029XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hU⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eB : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  have eZ : 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eB, eZ, X]
  obtain ⟨hd, hp⟩ := hc
  have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by rw [h] at hd ⊢; linear_combination t ^ 2 * hd)
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow J (U := env "c" + env "d" * t ^ 2) (V := 1 + -(env "a" * t) ^ 2) hp hc0
    (by linear_combination t ^ 2 * hd) hU
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "p" + -1 * env "n" * 2⁻¹)
    (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -P.pow (env "c") (env "p") * I.ext.fn "u" [t] * e1

theorem rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule033FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting.conditions rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting.body rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting.result rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  have hs := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + env "a" * env "c" + env "b" * env "c" * t = 1 + env "c" * (env "a" + env "b" * t) := by ring
  have eB : 1 + -1 * env "a" * env "c" + -1 * env "b" * env "c" * t = 1 + -(env "c" * (env "a" + env "b" * t)) := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [eA, eB, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

theorem rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting.heads rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting.heads], fun E _ => rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting.heads rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting.heads], fun E _ => rubi07_03_06Rule041ExpOfArctanhOfLinearRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

end OSR.Rubi
