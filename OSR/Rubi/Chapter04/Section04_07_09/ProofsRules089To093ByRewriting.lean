module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting_holds_real_integer_exponents : rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting.Holds .real := by
  intro env gs t source
  have H := source.self_of_nhds
  rcases hm : intValue? (env "m") with _ | m
  · simp [rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,RealFunctions.sec,RealFunctions.csc,Real.tan_eq_sin_div_cos,hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · simp [rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,RealFunctions.sec,RealFunctions.csc,Real.tan_eq_sin_div_cos,hn] at H
  have eq := gs _ (show rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting.conditions[1]! ∈ rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting.conditions by simp [rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting])
  simp [rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting,Condition.Holds,Defined,eval] at eq
  rw [(intValue?_eq_some_iff _ _).1 hm,(intValue?_eq_some_iff _ _).1 hn] at eq
  have mn : m+n=0 := by exact_mod_cast eq
  norm_num [rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,RealFunctions.sec,RealFunctions.csc,Real.tan_eq_sin_div_cos,hm,hn] at H
  have nonzero : (Real.cos (env "v")) ≠ 0 := by tauto
  have term : (env "a"*(Real.cos (env "v"))+env "b"*(Real.sin (env "v"))) = (env "a"+env "b"*((Real.sin (env "v"))/(Real.cos (env "v"))))*(Real.cos (env "v")) := by field_simp [nonzero]
  have domain : n<0 → (env "a"*(Real.cos (env "v"))+env "b"*(Real.sin (env "v"))) ≠ 0 := by
    intro neg
    rw [term]
    apply mul_ne_zero _ nonzero
    tauto
  have eqpow : ((Real.cos (env "v"))⁻¹)^m*(env "a"+env "b"*((Real.sin (env "v"))/(Real.cos (env "v"))))^n = (env "a"*(Real.cos (env "v"))+env "b"*(Real.sin (env "v")))^n := by
    have ind : m = -n := by omega
    rw [ind,term,mul_zpow,zpow_neg,inv_zpow,inv_inv,mul_comm]
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting,List.mem_singleton] at hj
    subst j
    filter_upwards with v
    simpa [rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,RealFunctions.sec,RealFunctions.csc,Real.tan_eq_sin_div_cos,hm,hn] using domain
  · filter_upwards with v
    simp [rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,RealFunctions.sec,RealFunctions.csc,Real.tan_eq_sin_div_cos]
  · have D := slopes _ (show rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting.integrals[0]! ∈ rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting.integrals by simp [rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting])
    rw [inv_zpow] at eqpow
    simpa [rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,RealFunctions.sec,RealFunctions.csc,Real.tan_eq_sin_div_cos,hm,hn,eqpow] using D

theorem rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting_holds_real_integer_exponents : rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting.Holds .real := by
  intro env gs t source
  have H := source.self_of_nhds
  rcases hm : intValue? (env "m") with _ | m
  · simp [rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,RealFunctions.sec,RealFunctions.csc,Real.cot_eq_cos_div_sin,hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · simp [rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,RealFunctions.sec,RealFunctions.csc,Real.cot_eq_cos_div_sin,hn] at H
  have eq := gs _ (show rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting.conditions[1]! ∈ rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting.conditions by simp [rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting])
  simp [rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting,Condition.Holds,Defined,eval] at eq
  rw [(intValue?_eq_some_iff _ _).1 hm,(intValue?_eq_some_iff _ _).1 hn] at eq
  have mn : m+n=0 := by exact_mod_cast eq
  norm_num [rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,RealFunctions.sec,RealFunctions.csc,Real.cot_eq_cos_div_sin,hm,hn] at H
  have nonzero : (Real.sin (env "v")) ≠ 0 := by tauto
  have term : (env "b"*(Real.cos (env "v"))+env "a"*(Real.sin (env "v"))) = (env "a"+env "b"*((Real.cos (env "v"))/(Real.sin (env "v"))))*(Real.sin (env "v")) := by
    field_simp [nonzero]
    ring
  have domain : n<0 → (env "b"*(Real.cos (env "v"))+env "a"*(Real.sin (env "v"))) ≠ 0 := by
    intro neg
    rw [term]
    apply mul_ne_zero _ nonzero
    tauto
  have eqpow : ((Real.sin (env "v"))⁻¹)^m*(env "a"+env "b"*((Real.cos (env "v"))/(Real.sin (env "v"))))^n = (env "b"*(Real.cos (env "v"))+env "a"*(Real.sin (env "v")))^n := by
    have ind : m = -n := by omega
    rw [ind,term,mul_zpow,zpow_neg,inv_zpow,inv_inv,mul_comm]
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting,List.mem_singleton] at hj
    subst j
    filter_upwards with v
    simpa [rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,RealFunctions.sec,RealFunctions.csc,Real.cot_eq_cos_div_sin,hm,hn] using domain
  · filter_upwards with v
    simp [rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,RealFunctions.sec,RealFunctions.csc,Real.cot_eq_cos_div_sin]
  · have D := slopes _ (show rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting.integrals[0]! ∈ rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting.integrals by simp [rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting])
    rw [inv_zpow] at eqpow
    simpa [rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,RealFunctions.sec,RealFunctions.csc,Real.cot_eq_cos_div_sin,hm,hn,eqpow] using D

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting.conditions rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting.body rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting.result rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "h" = h₀, env "p" = p, env "a" = a, env "c" = c, env "e" = e,
      env "f" = f, env "d" = d, env "b" = b, env "m" = m, env "n" = n at *
  have hw0 : c + d * I.cos (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (c + d * I.cos (e + f * x)) n)
  have key0 : a + b * I.cos (e + f * x) = a * c * I.sin (e + f * x) ^ 2 * (c + d * I.cos
      (e + f * x))⁻¹ := by
    have hb : b ≠ 0 := by tauto
    have h₁ : b * c + a * d = 0 := by tauto
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    have h₃ : b * d + a * c = 0 := by
      refine (mul_eq_zero.1 (?_ : b * (b * d + a * c) = 0)).resolve_left hb
      linear_combination a * h₁ - d * h₂
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.cos (e + f * x) * h₁ + I.cos (e + f * x) ^ 2 * h₃ - a * c * L.fn.sq
        (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, ⟨k2, hi1⟩, Hg1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : n = (k1 : 𝕜) + (k2 : 𝕜) := by linear_combination hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b * I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.cos (e + f * x) = (a - b * I.cos (e + f * x)) * (-d / b) by
          generalize I.cos (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), h, zero_mul])
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H3 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn2 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show a * (-(a * d) / b) * I.sin (e + f * x) ^ 2 * (-(a * d) / b + d * I.cos
        (e + f * x))⁻¹ = I.sin (e + f * x) * (a ^ 2 * I.sin (e + f * x) / (a - b * I.cos
        (e + f * x))) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
          h, zero_mul])
  have hz2 : I.sin (e + f * x) ^ (2 * k1) = (I.sin (e + f * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : (a - b * I.cos (e + f * x)) ^ (-k1) = ((a - b * I.cos (e + f * x)) ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := a * (-(a * d) / b) * I.sin (e + f * x) ^ 2 *
      (-(a * d) / b + d * I.cos (e + f * x))⁻¹) (e := (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * (I.sin
      (e + f * x) ^ k1) ^ 2 * ((a - b * I.cos (e + f * x)) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show a * (-(a * d) / b) * I.sin (e + f * x) ^ 2 * (-(a * d) / b + d * I.cos
          (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.sin (e + f * x) ^ (2 : ℤ) * (a - b * I.cos
          (e + f * x)) ^ (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            ← zpow_mul a, ← zpow_mul (I.sin (e + f * x)), ← zpow_mul
            (a - b * I.cos (e + f * x)), show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hz4 : (-1 : 𝕜) ^ (k1 + k2) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜) ^ k2 := zpow_eq_of_two_exponent_shift (m := k1) (n :=
      k2) (by norm_num) 1 1 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : d ^ (k1 + k2) = d ^ k1 * d ^ k2 := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H8 1 1 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz6 : (a - b * I.cos (e + f * x)) ^ (k1 + k2) = (a - b * I.cos (e + f * x)) ^ k1 *
      (a - b * I.cos (e + f * x)) ^ k2 := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) hn1 1 1 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz7 : b ^ (-k1 - k2) = (b ^ k1)⁻¹ * (b ^ k2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H4 (-1)
      (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.cos (e + f * x)) (e := (k1 : 𝕜) + (k2 : 𝕜))
      (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜) ^ k2 * (d ^ k1 * d ^ k2) * ((a - b * I.cos (e + f * x)) ^ k1 *
      (a - b * I.cos (e + f * x)) ^ k2) * ((b ^ k1)⁻¹ * (b ^ k2)⁻¹)) (k1 + k2)
      (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.cos (e + f * x) = (-1 : 𝕜) * d * (a - b * I.cos
          (e + f * x)) * b ^ (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 + k2) = -k1 - k2 by
            ring, hz4, hz5, hz6, hz7])
  have hp3 := L.pow_eq_of_zpow_eq (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (H3)
      (by push_cast; ring) (rfl)
  have hz8 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -(a * d) / b) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * a ^ k1 * d ^ k1 *
      (b ^ k1)⁻¹) k1 (H7)
      (by push_cast; ring) (by
      rw [show -(a * d) / b = (-1 : 𝕜) * a * d * b ^ (-1 : ℤ) by
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
            mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b,
            show (-1 : ℤ) * k1 = -k1 by ring, hz8])
  have hp5 := L.pow_eq_of_zpow_eq (v := I.sin (e + f * x)) (e := 2 * (k1 : 𝕜)) (r := (I.sin
      (e + f * x) ^ k1) ^ 2) (2 * k1) (hn2)
      (by push_cast; ring) (hz2)
  have hz9 : b ^ (-k2) = (b ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H4 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.cos (e + f * x)) (e := (k1 : 𝕜) +
      (k2 : 𝕜) + -1 * (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k2 * d ^ k2 * (a - b * I.cos (e + f * x)) ^ k2 *
      (b ^ k2)⁻¹) k2 ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.cos (e + f * x) = (-1 : 𝕜) * d * (a - b * I.cos
          (e + f * x)) * b ^ (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * k2 = -k2 by ring, hz9])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H10, hp5.1⟩, hp6.1⟩, ⟨hp3.1, hp4.1⟩, ?_⟩
  have hx1 : (a - b * I.cos (e + f * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx3 : b ^ k2 ≠ 0 := (zpow_ne_zero k2 H4)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g + h₀ * x) p = X3 at *
  generalize a ^ k1 = X4 at *
  generalize X1 ^ k1 = X5 at *
  generalize (a - b * X2) ^ k1 = X6 at *
  generalize (-1 : 𝕜) ^ k1 = X7 at *
  generalize (-1 : 𝕜) ^ k2 = X8 at *
  generalize d ^ k1 = X9 at *
  generalize d ^ k2 = X10 at *
  generalize (a - b * X2) ^ k2 = X11 at *
  generalize b ^ k1 = X12 at *
  generalize b ^ k2 = X13 at *
  field_simp <;> ring

theorem rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting_holds_real : rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting.HoldsForAllExponents .real := rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting_holds_complex : rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_09Rule089LinearPowerTimesTwoPowersOfLinearInCosRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
