module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules001To011OfExpOfArctanhTimesPowersOfLinear
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules013To037OfExpOfArctanhTimesPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules067To088WithExpOfArccoth
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.ScaledConjugatePowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: a power of a constant taken out of the integral

The function `u` in the integrands can be any function of `x`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, t0, hU⟩, hs⟩ := ht
  obtain ⟨⟨k, hk⟩, hp, hc0, a0⟩ := hc
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J (V := 1 + env "d" * (env "c" * t)⁻¹) hp hc0 (by field_simp) hU
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have w0 := mul_ne_zero a0 t0
  have n1 := L.pow.ne_zero _ _ (C.left 1)
  have n2 := L.pow.ne_zero _ _ (C.right 1)
  have e1 : 1 + (env "a" * t)⁻¹ ≠ 0 := by
    rw [show 1 + (env "a" * t)⁻¹ = (1 + env "a" * t) * (env "a" * t)⁻¹ by
      generalize env "a" * t = w at w0 ⊢
      field_simp
      ring]
    exact mul_ne_zero n1 (inv_ne_zero w0)
  have e2 : 1 + -(env "a" * t)⁻¹ ≠ 0 := by
    rw [show 1 + -(env "a" * t)⁻¹ = -1 * (1 + -(env "a" * t)) * (env "a" * t)⁻¹ by
      generalize env "a" * t = w at w0 ⊢
      field_simp
      ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) n2) (inv_ne_zero w0)
  have e3 := one_add_inv_zpow_ratio_eq w0 k
  have dk : P.powDefined (-1) k := L.pow.int_defined _ _ (by norm_num)
  have eB : 1 + -1 * 1 * (env "a" * t)⁻¹ = 1 + -(env "a" * t)⁻¹ := by ring
  have q1 : P.powDefined (1 + (env "a" * t)⁻¹) k := L.pow.int_defined _ _ e1
  have q2 : P.powDefined (1 + -(env "a" * t)⁻¹) k := L.pow.int_defined _ _ e2
  have q3 := L.pow_ne q2
  have q4 := zpow_ne_zero k e2
  simp only [hk, X, eB, one_mul, L.pow.pow_int] at *
  refine ⟨fun _ => 0, fun _ => (-1) ^ k * P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, *]
  · simp [-mul_inv_rev, -inv_pow, *]
  · rw [d3, ← e3]
    ring

theorem rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P)
    (H : ∀ {z p : 𝕜}, P.powDefined (1 + -z ^ 2) p → P.powDefined (1 + z) p ∧ P.powDefined (1 - z) p) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, x0, hU⟩, hs⟩ := ht
  obtain ⟨hd, hp, hc0⟩ := hc
  have t0 : t ≠ 0 := fun h => x0 (by rw [h]; ring)
  have a0 : env "a" ≠ 0 := fun h => hc0 (by rw [h] at hd; linear_combination hd)
  have eU : env "c" + env "d" * (t ^ 2)⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹ ^ 2) := by
    field_simp
    linear_combination hd
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J hp hc0 eU hU
  obtain ⟨f1, f2⟩ := H d2
  obtain ⟨f3, f4⟩ := J.conj 1 _ _ J.one f1 f2
  rw [show (1 + (env "a" * t)⁻¹) * (1 - (env "a" * t)⁻¹) = 1 + -(env "a" * t)⁻¹ ^ 2 by ring] at f4
  have eB : 1 + -1 * 1 * (env "a" * t)⁻¹ = 1 - (env "a" * t)⁻¹ := by ring
  simp only [eB, one_mul]
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, *]
  · simp [-mul_inv_rev, -inv_pow, *]
  · rw [d3, f4]
    ring

theorem rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E) powDefined_one_add_and_one_sub_real⟩

theorem rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.heads], fun E _ => rubi07_03_06Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E) powDefined_one_add_and_one_sub_complex⟩

theorem rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting.conditions rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting.body rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting.result rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, k, hk⟩ := hc
  have a0 := left_ne_zero_of_mul w0
  have t0 := right_ne_zero_of_mul w0
  have eU : env "c" + env "d" * t ^ 2 = env "d" * (t ^ 2 * (1 + -1 * 1 * (env "a" ^ 2 * t ^ 2)⁻¹)) := by
    field_simp
    linear_combination hd
  have u0 := L.pow.ne_zero _ _ hU
  rw [eU] at u0
  have d0 := left_ne_zero_of_mul u0
  have v0 := right_ne_zero_of_mul (right_ne_zero_of_mul u0)
  have q1 := L.pow.int_defined _ k d0
  have q2 := L.pow.int_defined _ k v0
  have q3 := L.pow.int_defined _ (2 * k) t0
  have e2 := L.pow.pow_int t (2 * k)
  push_cast at q3 e2
  have q4 : P.powDefined (1 + -(env "a" ^ 2 * t ^ 2)⁻¹) k := by simpa only [mul_one, neg_one_mul] using q2
  simp only [hk, eU, e2, L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => env "d" ^ k, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, *]
  · simp [-mul_inv_rev, -inv_pow, *]
  · rw [mul_zpow, mul_zpow, zpow_mul]
    norm_cast
    ring

theorem rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting.heads rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting.heads], fun E _ => rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting.heads rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting.heads], fun E _ => rubi07_03_06Rule075FunctionTimesQuadraticBinomialPowerTimesExpOfArccothRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

theorem rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting.conditions rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting.body rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting.result rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, x0, hU⟩, w0, hs⟩ := ht
  obtain ⟨hd, hp, ⟨j, hj⟩, k, hk⟩ := hc
  have a0 := left_ne_zero_of_mul w0
  have t0 := right_ne_zero_of_mul w0
  have eU : env "c" + env "d" * (t ^ 2)⁻¹ = env "c" * (1 + -(env "a" * t)⁻¹ ^ 2) := by
    field_simp
    linear_combination hd
  have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul (eU ▸ L.pow.ne_zero _ _ hU)
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J hp hc0 eU hU
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  replace X := X (env "n")
  have hl : env "p" + -1 * env "n" * 2⁻¹ = ((j - k : ℤ) : 𝕜) := by push_cast; rw [← hj, ← hk]; ring
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := env "n" * 2⁻¹) (r := env "p" + env "n" * 2⁻¹) (s := env "p" + -1 * env "n" * 2⁻¹)
    (by ring) (by ring)
  have eA : 1 + (env "a" * t)⁻¹ = (1 + env "a" * t) * (env "a" * t)⁻¹ := by
    generalize env "a" * t = w at w0 ⊢
    field_simp
    ring
  have eB : 1 + -(env "a" * t)⁻¹ = (-1 + env "a" * t) * (env "a" * t)⁻¹ := by
    generalize env "a" * t = w at w0 ⊢
    field_simp
    ring
  have n1 := left_ne_zero_of_mul (eA ▸ L.pow.ne_zero _ _ (C.left 1))
  have n2 := left_ne_zero_of_mul (eB ▸ L.pow.ne_zero _ _ (C.right 1))
  have q1 := L.pow.int_defined _ j a0
  have q2 := L.pow.int_defined _ j t0
  have q3 := L.pow.int_defined _ k n1
  have q4 := L.pow.int_defined _ (j - k) n2
  have z1 := zpow_ne_zero j a0
  have z2 := zpow_ne_zero j t0
  rw [hk, hl, L.pow.pow_int, L.pow.pow_int, eA, eB, mul_zpow, mul_zpow, ← eA, ← eB] at e1
  have e4 : ((env "a" * t)⁻¹) ^ k * ((env "a" * t)⁻¹) ^ (j - k) = (env "a" ^ j)⁻¹ * (t ^ j)⁻¹ := by
    rw [← zpow_add₀ (inv_ne_zero w0), add_sub_cancel, inv_zpow, mul_zpow, mul_inv]
  have q5 : P.powDefined (-1 + env "a" * t) (j - k) := by exact_mod_cast q4
  simp only [hj, hk, hl, X, d3, L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => P.pow (env "c") (env "p") * (env "a" ^ j)⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, *]
  · simp [-mul_inv_rev, -inv_pow, *]
  · linear_combination -P.pow (env "c") (env "p") * I.ext.fn "u" [t] * e1 - P.pow (env "c") (env "p") * I.ext.fn "u" [t] * (1 + env "a" * t) ^ k * (-1 + env "a" * t) ^ (j - k) * e4

theorem rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting.heads rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting.heads], fun E _ => rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting.heads rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting.heads], fun E _ => rubi07_03_06Rule077FunctionTimesBinomialPowerTimesExpOfArccothRewriting_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

end OSR.Rubi
