module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules048To065OfExpOfArccothTimesPowersOfLinearOrBinomial
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules067To088WithExpOfArccoth
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.ScaledConjugatePowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: exponentials of `arctanh(1/(a x))` with the substitution `y = 1/x`

With `w = 1/(a x)` the exponential is `(1 + w)^(n/2)/(1 - w)^(n/2)` wherever `arctanh(w)` has a value (`conjugatePowers_arctanh`). -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_06Rule048ExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule048ExpOfArccothSubstitution.conditions rubi07_03_06Rule048ExpOfArccothSubstitution.body rubi07_03_06Rule048ExpOfArccothSubstitution.result rubi07_03_06Rule048ExpOfArccothSubstitution.integrals rubi07_03_06Rule048ExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  simp only [rubi07_03_06Rule048ExpOfArccothSubstitution, exponentialOfNTimesArctanhOfAx, powerOfOnePlusAxToHalfOfNPlusOne, reciprocalExpression, powerOfOneMinusAxTimesSqrtOfOneMinusASquaredXSquared, aTimesX, Toolkit.integerOne, Toolkit.integerNegativeOne, integerTwo, halfOfNMinusOne, halfOfNPlusOne, variableN, variableA, Toolkit.variableX] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  obtain ⟨z1, z2⟩ := C.root_defined L
  have e1 := C.root L (k := env "n" * 2⁻¹) (r := (env "n" + 1) * 2⁻¹) (s := (env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [e1]
    simp only [inv_pow]
    field_simp

theorem rubi07_03_06Rule048ExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule048ExpOfArccothSubstitution.heads rubi07_03_06Rule048ExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule048ExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule048ExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule048ExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule048ExpOfArccothSubstitution.heads rubi07_03_06Rule048ExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule048ExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule048ExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution.conditions rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution.body rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution.result rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution.integrals rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  simp only [rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution, exponentialOfNTimesArctanhOfAx, powerOfOnePlusAxToHalfOfNPlusOne, reciprocalExpression, powerOfOneMinusAxTimesSqrtOfOneMinusASquaredXSquared, aTimesX, Toolkit.integerOne, Toolkit.integerNegativeOne, integerTwo, halfOfNMinusOne, halfOfNPlusOne, variableN, variableA, Toolkit.variableX] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  obtain ⟨z1, z2⟩ := C.root_defined L
  have e1 := C.root L (k := env "n" * 2⁻¹) (r := (env "n" + 1) * 2⁻¹) (s := (env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [e1, r2]
    field_simp

theorem rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule049XPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule050ExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule050ExpOfArccothSubstitution.conditions rubi07_03_06Rule050ExpOfArccothSubstitution.body rubi07_03_06Rule050ExpOfArccothSubstitution.result rubi07_03_06Rule050ExpOfArccothSubstitution.integrals rubi07_03_06Rule050ExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  simp only [rubi07_03_06Rule050ExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · simp only [inv_pow]
    field_simp

theorem rubi07_03_06Rule050ExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule050ExpOfArccothSubstitution.heads rubi07_03_06Rule050ExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule050ExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule050ExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule050ExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule050ExpOfArccothSubstitution.heads rubi07_03_06Rule050ExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule050ExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule050ExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution.conditions rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution.body rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution.result rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution.integrals rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  simp only [rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [r2]
    field_simp

theorem rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule051XPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution.conditions rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution.body rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution.result rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution.integrals rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "d") (env "n"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hU, w0, hs⟩ := ht
  obtain ⟨hd, hp, hn⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * t = t * (env "d" * (1 + -(env "a" * t)⁻¹)) := by
    field_simp
    linear_combination hd
  have eV : env "d" + env "c" * t⁻¹ = env "d" * (1 + -(env "a" * t)⁻¹) := by
    field_simp
    linear_combination hd
  rw [eU] at hU
  simp only [eU, eV]
  obtain ⟨T, T0, u1, u2, u3⟩ := L.pow_mul_int hp hU
  have D0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ u1)
  obtain ⟨s1, s2, s3⟩ := C.scaled L J (n := env "n") (q := env "p" + -1 * env "n") (k := env "n" * 2⁻¹) hn u1 (by ring) (by ring)
  have s4 := s2
  rw [neg_one_mul] at s4
  have q2 : P.powDefined t⁻¹ 2 := by simpa using L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have p2 : P.pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  obtain ⟨y1, y2⟩ := u3 2 q2
  rw [add_comm] at y1 y2
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [u2, y2, p2, mul_assoc T, ← s3]
    field_simp
  · simp [t0, *]
  · ring

theorem rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule054LinearPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution.conditions rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution.body rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution.result rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution.integrals rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "d") (env "p"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hU, w0, hs⟩ := ht
  obtain ⟨hp, hd⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * t = t * (env "d" * (1 + env "c" * t⁻¹ * (env "d")⁻¹)) := by field_simp; ring
  rw [eU] at hU
  simp only [eU]
  obtain ⟨T, T0, u1, u2, u3⟩ := L.pow_mul_int hp hU
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J (.inl hp) hd rfl u1
  have q2 : P.powDefined t⁻¹ 2 := by simpa using L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have p2 : P.pow t⁻¹ 2 = (t ^ 2)⁻¹ := by simpa using L.pow.pow_int t⁻¹ 2
  obtain ⟨y1, y2⟩ := u3 2 q2
  rw [add_comm] at y1 y2
  have eN : P.pow (1 + -(env "a" * t)⁻¹) (-1 * env "n" * 2⁻¹) = (P.pow (1 + -(env "a" * t)⁻¹) (env "n" * 2⁻¹))⁻¹ := by
    rw [← L.pow_neg (C.right _)]; congr 1; ring
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [u2, y2, p2, d3, eN]
    field_simp
  · simp [t0, *]
  · ring

theorem rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule055LinearPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution.conditions rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution.body rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution.result rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution.integrals rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "d") (env "n"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hp, hn⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * t = t * (env "d" * (1 + -(env "a" * t)⁻¹)) := by
    field_simp
    linear_combination hd
  have eV : env "d" + env "c" * t⁻¹ = env "d" * (1 + -(env "a" * t)⁻¹) := by
    field_simp
    linear_combination hd
  rw [eU] at hU
  simp only [eU, eV]
  obtain ⟨T, T0, u1, u2, u3⟩ := L.pow_mul_int hp hU
  have D0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ u1)
  obtain ⟨s1, s2, s3⟩ := C.scaled L J (n := env "n") (q := env "p" + -1 * env "n") (k := env "n" * 2⁻¹) hn u1 (by ring) (by ring)
  have s4 := s2
  rw [neg_one_mul] at s4
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  obtain ⟨y1, y2⟩ := u3 _ r1
  rw [show env "m" + 2 + env "p" = env "m" + env "p" + 2 by ring] at y1 y2
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [u2, y2, r2, mul_assoc, mul_assoc T, ← s3]
    field_simp
  · simp [t0, *]
  · ring

theorem rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule058XPowerTimesLinearPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution.conditions rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution.body rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution.result rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution.integrals rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "n"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution, exponentialOfNTimesArctanhOfAx, powerOfOnePlusAxToHalfOfNPlusOne, reciprocalExpression, powerOfOneMinusAxTimesSqrtOfOneMinusASquaredXSquared, aTimesX, Toolkit.integerOne, Toolkit.integerNegativeOne, integerTwo, halfOfNMinusOne, halfOfNPlusOne, variableN, variableA, Toolkit.variableX] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hn⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * t⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹) := by
    field_simp
    linear_combination hd
  rw [eU] at hU
  simp only [eU]
  have D0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hU)
  obtain ⟨s1, s2, s3⟩ := C.scaled L J (n := env "n") (q := env "p" + -1 * env "n") (k := env "n" * 2⁻¹) hn hU (by ring) (by ring)
  have s4 := s2
  rw [neg_one_mul] at s4
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [← s3]
    simp only [inv_pow]
    field_simp
  · simp [t0, *]
  · ring

theorem rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule061BinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.conditions rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.body rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.result rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.integrals rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "n"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hn⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * t⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹) := by
    field_simp
    linear_combination hd
  rw [eU] at hU
  simp only [eU]
  have D0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hU)
  obtain ⟨s1, s2, s3⟩ := C.scaled L J (n := env "n") (q := env "p" + -1 * env "n") (k := env "n" * 2⁻¹) hn hU (by ring) (by ring)
  have s4 := s2
  rw [neg_one_mul] at s4
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [r2, mul_assoc, ← s3]
    field_simp
  · simp [t0, *]
  · ring

theorem rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule063XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution.conditions rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution.body rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution.result rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution.integrals rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "p"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J (V := 1 + env "d" * t⁻¹ * (env "c")⁻¹) hp hc0 (by field_simp) hU
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3]
    simp only [inv_pow]
    field_simp
  · simp [t0, *]
  · ring

theorem rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule062BinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.conditions rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.body rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.result rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.integrals rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "p"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J (V := 1 + env "d" * t⁻¹ * (env "c")⁻¹) hp hc0 (by field_simp) hU
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2]
    field_simp
  · simp [t0, *]
  · ring

theorem rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule064XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.conditions rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.body rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.result rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.integrals rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "p"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J (V := 1 + env "d" * t⁻¹ * (env "c")⁻¹) hp hc0 (by field_simp) hU
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2]
    field_simp
  · simp [t0, *]
  · linear_combination -P.pow (env "c") (env "p") * z * r4

theorem rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule065XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution.conditions rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution.body rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution.result rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution.integrals rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "p"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hp⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * (t ^ 2)⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹ ^ 2) := by
    field_simp
    linear_combination hd
  have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul (eU ▸ L.pow.ne_zero _ _ hU)
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J hp hc0 eU hU
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "p" + -1 * env "n" * 2⁻¹)
    (by ring) (by ring)
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, mul_assoc, e1]
    simp only [inv_pow]
    field_simp
  · simp [t0, *]
  · ring

theorem rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule078BinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.conditions rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.body rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.result rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.integrals rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "p"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hp⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * (t ^ 2)⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹ ^ 2) := by
    field_simp
    linear_combination hd
  have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul (eU ▸ L.pow.ne_zero _ _ hU)
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J hp hc0 eU hU
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "p" + -1 * env "n" * 2⁻¹)
    (by ring) (by ring)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2, mul_assoc (P.pow t (env "m")), mul_assoc (P.pow (env "c") (env "p")), e1]
    field_simp
  · simp [t0, *]
  · ring

theorem rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule079XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.conditions rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.body rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.result rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.integrals rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.substs := by
  have L := F.toInterpretationLaws
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨P.pow (env "c") (env "p"), fun t ht => ?_⟩
  simp only [rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hp⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have eA : 1 + t⁻¹ * (env "a")⁻¹ = 1 + (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eB : 1 + -1 * t⁻¹ * (env "a")⁻¹ = 1 + -(env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + -1 * t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + -(env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [eA, eB, eZ, X, one_mul]
  have eU : env "c" + env "d" * (t ^ 2)⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹ ^ 2) := by
    field_simp
    linear_combination hd
  have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul (eU ▸ L.pow.ne_zero _ _ hU)
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J hp hc0 eU hU
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "p" + -1 * env "n" * 2⁻¹)
    (by ring) (by ring)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2, mul_assoc (P.pow t (env "m")), mul_assoc (P.pow (env "c") (env "p")), e1]
    field_simp
  · simp [t0, *]
  · linear_combination -P.pow (env "c") (env "p") * z * r4

theorem rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads], fun E _ => rubi07_03_06Rule080XPowerTimesBinomialPowerTimesExpOfArccothSubstitution_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

end OSR.Rubi
