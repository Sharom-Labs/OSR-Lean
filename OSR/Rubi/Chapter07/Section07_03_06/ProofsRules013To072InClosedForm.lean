module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules013To037OfExpOfArctanhTimesPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules048To065OfExpOfArccothTimesPowersOfLinearOrBinomial
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules067To088WithExpOfArccoth
public import OSR.Toolkit.LinearCombinationFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialArctanh
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: powers of `c - a² c x²` times `exp(n arctanh(a x))` or `exp(n arctanh(1/(a x)))` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws [CharZero 𝕜] (F : InverseFunctionLawsNearPoint I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.conditions rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.body rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.result := by
  have L := F.toInterpretationLaws
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hA, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
  have r0 := L.root_ne_zero hr u0
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have a0 : env "a" ≠ 0 := by tauto
  have m0 : env "n" ^ 2 + -1 * 1 ≠ 0 := fun h => hc.2.1 (by linear_combination h)
  have H := (L.hasDerivAt_linear_div_root_quadratic_mul_exp (n := env "n") (env "n") (-1 * env "a") (hasDerivAt_arctanh_mul_eq_div_quadratic F.inverse hd hA u0) hr u0).const_mul ((env "a" * env "c" * (env "n" ^ 2 + -1 * 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨hA, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
    have r0 := L.root_ne_zero hr u0
    refine ⟨hA, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals assumption
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    generalize em : env "n" ^ 2 + -1 * 1 = m at m0 ⊢
    field_simp
    rw [← eU, ← em, hd']
    ring

theorem rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi07_03_06Rule013ExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

theorem rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm_holds_of_laws [CharZero 𝕜] (F : InverseFunctionLawsNearPoint I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm.conditions rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm.body rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm.result := by
  have L := F.toInterpretationLaws
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hA, u0⟩ := ht
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have a0 : env "a" ≠ 0 := by tauto
  have n0 : env "n" ≠ 0 := by tauto
  have H := (L.hasDerivAt_exp_const_mul (n := env "n") (hasDerivAt_arctanh_mul_eq_div_quadratic F.inverse hd hA u0)).const_mul ((env "a" * env "c" * env "n")⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · refine ⟨hv.1, ?_⟩
    repeat' apply mul_ne_zero
    all_goals assumption
  · clear H
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp

theorem rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm.heads rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm.heads], fun E _ => rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm.heads rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm.heads], fun E _ => rubi07_03_06Rule015ExpOfArctanhOverQuadraticBinomialClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

theorem rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws [CharZero 𝕜] (F : InverseFunctionLawsNearPoint I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.conditions rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.body rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.result := by
  have L := F.toInterpretationLaws
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hA, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
  have r0 := L.root_ne_zero hr u0
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have d0 : env "d" ≠ 0 := by tauto
  have a0 : env "a" ≠ 0 := fun h => d0 (by have := hd; rw [h] at this; linear_combination this)
  have m0 : env "n" ^ 2 + -1 * 1 ≠ 0 := fun h => hc.2.1 (by linear_combination h)
  have H := (L.hasDerivAt_linear_div_root_quadratic_mul_exp (n := env "n") 1 (-1 * env "a" * env "n") (hasDerivAt_arctanh_mul_eq_div_quadratic F.inverse hd hA u0) hr u0).const_mul ((env "d" * (env "n" ^ 2 + -1 * 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨hA, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
    have r0 := L.root_ne_zero hr u0
    refine ⟨hA, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals assumption
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    generalize em : env "n" ^ 2 + -1 * 1 = m at m0 ⊢
    field_simp
    rw [← eU, ← em, hd']
    ring

theorem rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi07_03_06Rule022XTimesExpOfArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

theorem rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm_holds_of_laws [CharZero 𝕜] (F : InverseFunctionLawsNearPoint I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm.conditions rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm.body rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm.result := by
  have L := F.toInterpretationLaws
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, hA⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq_add_int 1 h (by push_cast; ring)
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have d0 : env "d" ≠ 0 := by tauto
  have a0 : env "a" ≠ 0 := fun h => d0 (by have := hd; rw [h] at this; linear_combination this)
  have m0 : env "n" ^ 2 + -1 * 1 ≠ 0 := fun h => hc.2.2.1 (by linear_combination h)
  have n0 : env "n" ≠ 0 := by tauto
  have hq : 2 * (env "p" + 1) = -env "n" ^ 2 := by linear_combination hc.2.1
  have H := (L.hasDerivAt_linear_mul_quadratic_pow_mul_exp (n := env "n") 1 (-1 * env "a" * env "n") (hasDerivAt_arctanh_mul_eq_div_quadratic F.inverse hd hA u0) hp).const_mul ((env "a" * env "d" * env "n" * (env "n" ^ 2 + -1 * 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · refine ⟨⟨hp1 _ hv.1, hv.2⟩, ?_⟩
    repeat' apply mul_ne_zero
    all_goals assumption
  · clear H
    simp only [hq]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    generalize em : env "n" ^ 2 + -1 * 1 = m at m0 ⊢
    field_simp
    rw [← eU, ← em, hd']
    ring

theorem rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm.heads rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm.heads], fun E _ => rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm.heads rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm.heads], fun E _ => rubi07_03_06Rule025XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

theorem rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm_holds_of_laws [CharZero 𝕜] (F : InverseFunctionLawsNearPoint I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm.conditions rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm.body rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm.result := by
  have L := F.toInterpretationLaws
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨⟨w0, hA⟩, u0⟩ := ht
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have a0 := left_ne_zero_of_mul w0
  have n0 : env "n" ≠ 0 := by tauto
  have H := (L.hasDerivAt_exp_const_mul (n := env "n") (hasDerivAt_arctanh_inv_mul_eq_div_quadratic F.inverse hd w0 hA u0)).const_mul ((env "a" * env "c" * env "n")⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · refine ⟨hv.1, ?_⟩
    repeat' apply mul_ne_zero
    all_goals assumption
  · clear H
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    field_simp

theorem rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm.heads rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm.heads], fun E _ => rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm.heads rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm.heads], fun E _ => rubi07_03_06Rule067ExpOfArccothOverQuadraticBinomialClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

theorem rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws [CharZero 𝕜] (F : InverseFunctionLawsNearPoint I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm.conditions rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm.body rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm.result := by
  have L := F.toInterpretationLaws
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨⟨w0, hA⟩, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
  have r0 := L.root_ne_zero hr u0
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have a0 := left_ne_zero_of_mul w0
  have m0 : env "n" ^ 2 + -1 * 1 ≠ 0 := fun h => hc.2 (by linear_combination h)
  have H := (L.hasDerivAt_linear_div_root_quadratic_mul_exp (n := env "n") (env "n") (-1 * env "a") (hasDerivAt_arctanh_inv_mul_eq_div_quadratic F.inverse hd w0 hA u0) hr u0).const_mul ((env "a" * env "c" * (env "n" ^ 2 + -1 * 1))⁻¹)
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨⟨w0, hA⟩, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
    have r0 := L.root_ne_zero hr u0
    refine ⟨⟨w0, hA⟩, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals assumption
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    generalize em : env "n" ^ 2 + -1 * 1 = m at m0 ⊢
    field_simp
    rw [← eU, ← em, hd']
    ring

theorem rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi07_03_06Rule068ExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

theorem rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws [CharZero 𝕜] (F : InverseFunctionLawsNearPoint I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm.conditions rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm.body rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm.result := by
  have L := F.toInterpretationLaws
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨⟨w0, hA⟩, h1, _⟩ := ht
  obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
  have r0 := L.root_ne_zero hr u0
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have a0 := left_ne_zero_of_mul w0
  have m0 : env "n" ^ 2 + -1 * 1 ≠ 0 := fun h => hc.2 (by linear_combination h)
  have H := (L.hasDerivAt_linear_div_root_quadratic_mul_exp (n := env "n") 1 (-1 * env "a" * env "n") (hasDerivAt_arctanh_inv_mul_eq_div_quadratic F.inverse hd w0 hA u0) hr u0).const_mul ((-1 * (env "a" ^ 2 * env "c" * (env "n" ^ 2 + -1 * 1))⁻¹))
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · obtain ⟨⟨w0, hA⟩, h1, _⟩ := hv
    obtain ⟨hr, u0, e1⟩ := L.pow_three_halves_of_int_or_defined h1
    have r0 := L.root_ne_zero hr u0
    refine ⟨⟨w0, hA⟩, hr, ?_⟩
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact pow_ne_zero _ a0
  · clear H
    simp only [e1]
    generalize I.root (env "c" + env "d" * t ^ 2) 2 = r at *
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    generalize em : env "n" ^ 2 + -1 * 1 = m at m0 ⊢
    field_simp
    rw [← eU, ← em, hd']
    ring

theorem rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi07_03_06Rule070XTimesExpOfArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

theorem rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm_holds_of_laws [CharZero 𝕜] (F : InverseFunctionLawsNearPoint I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm.conditions rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm.body rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm.result := by
  have L := F.toInterpretationLaws
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hd := hc.1
  obtain ⟨hp, ⟨w0, hA⟩⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have hp1 : ∀ u, P.powDefined u (env "p") → P.powDefined u (env "p" + 1) := fun u h =>
    L.pow.defined_of_eq_add_int 1 h (by push_cast; ring)
  have c0 : env "c" ≠ 0 := fun h => u0 (by have := hc.1; rw [h] at this ⊢; linear_combination t ^ 2 * this)
  have a0 := left_ne_zero_of_mul w0
  have m0 : env "n" ^ 2 + -1 * 1 ≠ 0 := fun h => hc.2.2.1 (by linear_combination h)
  have n0 : env "n" ≠ 0 := by tauto
  have hq : 2 * (env "p" + 1) = -env "n" ^ 2 := by linear_combination hc.2.1
  have H := (L.hasDerivAt_linear_mul_quadratic_pow_mul_exp (n := env "n") (env "n") (2 * (env "p" + 1) * env "a") (hasDerivAt_arctanh_inv_mul_eq_div_quadratic F.inverse hd w0 hA u0) hp).const_mul ((-1 * (env "a" ^ 3 * env "c" * env "n" ^ 2 * (env "n" ^ 2 + -1 * 1))⁻¹))
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨?_, by simp only [mul_inv]; ring⟩⟩
  rotate_left
  · refine ⟨⟨hp1 _ hv.1, hv.2⟩, ?_⟩
    repeat' apply mul_ne_zero
    all_goals first | assumption | exact pow_ne_zero _ ‹_›
  · clear H
    simp only [hq]
    generalize P.pow (env "c" + env "d" * t ^ 2) (env "p") = Q
    generalize I.exp _ = E
    obtain hd' : env "d" = -(env "a" ^ 2 * env "c") := by linear_combination hd
    generalize eU : env "c" + env "d" * t ^ 2 = u at u0 ⊢
    generalize em : env "n" ^ 2 + -1 * 1 = m at m0 ⊢
    field_simp
    rw [← eU, ← em, hd']
    ring

theorem rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm.heads rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm.heads], fun E _ => rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm.heads rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm.heads], fun E _ => rubi07_03_06Rule072XSquaredTimesQuadraticBinomialPowerTimesExpOfArccothClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

/-- `(c + d x)^p = (c - a c x)^p` and `Section07_03_06.exponentialExpression(2 p arctanh(1/(a x)))`: their product is a constant times `(1 + a x)^p`. -/
theorem rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm_holds_of_laws [CharZero 𝕜] (F : InverseFunctionLawsNearPoint I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm.conditions rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm.body rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm.result := by
  have L := F.toInterpretationLaws
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨hd, hn, hp1⟩ := hc
  obtain ⟨hp, w0, hA⟩ := ht
  have u0 := L.pow.ne_zero _ _ hp
  have a0 := left_ne_zero_of_mul w0
  have c0 : env "c" ≠ 0 := fun h => u0 (by rw [h] at hd ⊢; linear_combination t * hd)
  have m0 : env "p" + 1 ≠ 0 := fun h => hp1 (by linear_combination h)
  have hd' : env "d" = -(env "a" * env "c") := by linear_combination hd
  have hn' : env "n" = 2 * env "p" := by rw [hn]; field_simp
  have dY := (F.inverse.hasDerivAt_arctanh _ hA).comp t ((by simpa using (hasDerivAt_id' t).const_mul (env "a") :
    HasDerivAt (fun v => env "a" * v) (env "a") t).fun_inv w0)
  have dl : HasDerivAt (fun v => 1 + env "a" * v) (env "a") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "a")).const_add 1
  have du : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have H := ((dl.fun_mul (L.hasDerivAt_pow_comp du (.inr hp))).fun_mul (L.hasDerivAt_exp_const_mul (n := env "n") dY)).mul_const
    (env "a" * (env "p" + 1))⁻¹
  refine ⟨_, _, H, ?_, hF.mono fun v hv => ⟨⟨hv, mul_ne_zero a0 m0⟩, rfl⟩⟩
  have e1 : P.pow (env "c" + env "d" * t) (env "p" + -1) =
      P.pow (env "c" + env "d" * t) (env "p") * (env "c" + env "d" * t)⁻¹ := by
    simpa using L.pow.pow_eq_pow_mul_zpow (p := env "p") (q := env "p" + -1) (-1) u0 (by push_cast; ring)
  have h1 := F.inverse.arctanh_ne _ hA
  have e2 : 1 + -(env "a" * t)⁻¹ ^ 2 = (env "a" * t + 1) * (env "a" * t + -1) * ((env "a" * t) ^ 2)⁻¹ := by
    generalize env "a" * t = w at w0 ⊢
    field_simp
    ring
  rw [show 1 - (env "a" * t)⁻¹ ^ 2 = 1 + -(env "a" * t)⁻¹ ^ 2 by ring, e2] at h1
  have z0 := left_ne_zero_of_mul h1
  have z1 := left_ne_zero_of_mul z0
  have z2 := right_ne_zero_of_mul z0
  have e3 : env "c" + env "d" * t = -(env "c" * (env "a" * t + -1)) := by rw [hd']; ring
  clear H
  simp only [e1, e2, Function.comp_apply]
  generalize P.pow _ (env "p") = Q
  generalize I.exp _ = E
  rw [e3, hd', hn']
  generalize env "a" * t = w at w0 z1 z2 ⊢
  field_simp
  ring

theorem rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm.heads rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm.heads], fun E _ => rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

theorem rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm.heads rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm.heads], fun E _ => rubi07_03_06Rule056LinearPowerTimesExpOfArccothClosedForm_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E)⟩

end OSR.Rubi
