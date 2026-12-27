module

public import OSR.Rubi.Chapter03.Section03_02_03.ProofsRule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting -- shake: keep (proof discovery)
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_03.ProofsRules011To015OfPowersOfLinearInLogUnevaluatedOrBySubstitution
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseFunctionPowers
import OSR.Toolkit.RealRule
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.3: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting.conditions rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting.body rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting.result rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting, uTimesPowerOfLogarithmOfETimesPower, fTimesProductOfLinearPowersPAndQ,
      variableExpression, fTimesProportionalLinearPowerPPlusQ,
      Section03_02_03.conditionDeterminantIsZero, Toolkit.productExpression,
      powerExpression, linearAPlusBTimesX,
      linearCPlusDTimesX, Toolkit.sumExpression, AllConditionsHold,
      ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "u" = u, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q, env "r" = r, env "s" = s at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  have hn1 : -d ≠ 0 := fun h => H6 (by linear_combination -h)
  obtain rfl : a = -(b * c) / -d := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨⟨H10, H11⟩, H12⟩, H13⟩, H14⟩ := hF
  have hz1 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 (-1) 0 (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := -(b * c) / -d + b * x) (e := (k1 : 𝕜)) (r := b ^ k1 *
      (c + d * x) ^ k1 * (d ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show -(b * c) / -d + b * x = b * (c + d * x) * d ^ (-1 : ℤ) by
          field_simp, mul_zpow, mul_zpow, ← zpow_mul d, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hp2 := L.pow_eq_of_zpow_eq (v := b) (e := (k1 : 𝕜)) (r := b ^ k1) k1 (H4)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H6)
      (by ring) (rfl)
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp4 := L.shift (v := c + d * x) (e := (k1 : 𝕜) + q) (r := P.pow (c + d * x) q *
      (c + d * x) ^ k1) 1 k1 H11 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H12 H13 H14 ⊢
  have hp5 := L.shift (v := b ^ k1 * f * (d ^ k1)⁻¹ * (P.pow (c + d * x) q * (c + d * x) ^ k1))
      (e := r) (r := P.pow (f * (b ^ k1 * (c + d * x) ^ k1 * (d ^ k1)⁻¹) * P.pow
      (c + d * x) q) r) 1 0 H12 (by
      (generalize d ^ k1 = X4 at *; generalize (c + d * x) ^ k1 = X3 at *; generalize b ^ k1 = X2
        at *; generalize P.pow (c + d * x) q = X1 at *; field_simp))
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, and_true]
  exact ⟨⟨⟨⟨⟨hp2.1, hp3.1, (zpow_ne_zero k1 H6)⟩, hp4.1⟩, hp5.1⟩, H13⟩, H14⟩

theorem rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting_holds_real : rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting_holds_off_all_cuts : rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting.HoldsOffAllCuts .complex := rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting_holds_complex : rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting_holds_off_all_cuts

theorem rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate_holds_real : CalculusRule.HoldsForAllExponents rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate .real :=
  substitutionHoldsForAllExponents_of_constant_factor_near (by decide) fun env H₀ => by
    have hq₁ := (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
    simp [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] at hq₁
    have hq₂ := (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    simp [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] at hq₂
    have hC := (H₀ _ (List.mem_of_getElem? (i := 2) rfl))
    simp [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] at hC
    refine ⟨2 * (env "e") * (env "g") * ((env "C") * ((env "e") * (env "f") - (env "d") *
        (env "g")))⁻¹, fun v => √((env "d") + (env "e") * v) * (√((env "f") + (env "g") * v))⁻¹,
        fun v hF => ?_⟩
    dsimp only [rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionNondegenerate] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_ln_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values,
      Function.update_self, Function.update_of_ne, true_and, and_true, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨hC, hD⟩ := hC
    have he : (env "e") ≠ 0 := fun h => by
      rw [h] at hq₂ hD
      simp only [mul_zero, zero_mul, zero_add, neg_eq_zero, hC, false_or, mul_eq_zero] at hq₂ hD
      exact hD hq₂
    have hg : (env "g") ≠ 0 := fun h => by
      rw [h] at hq₂ hD
      simp only [mul_zero, zero_add, add_zero, neg_zero, neg_eq_zero, hC, false_or,
          mul_eq_zero] at hq₂ hD
      exact hD hq₂
    have hm : (env "c") * √((env "d") + (env "e") * v) * (√((env "f") + (env "g") * v))⁻¹ =
        (env "c") * (√((env "d") + (env "e") * v) * (√((env "f") + (env "g") * v))⁻¹) :=
        mul_assoc _ _ _
    rw [hm] at hF₀ ⊢
    obtain ⟨⟨⟨k₁, k₂⟩, k₃⟩, hQ⟩ := hF₀
    have e₁ : (env "e") * (env "g") * ((env "A") + (env "B") * v + (env "C") * v ^ 2) = (env "C") *
        (((env "d") + (env "e") * v) * ((env "f") + (env "g") * v)) := by
      linear_combination v * hq₂ - hq₁
    have h₀ := mul_ne_zero (mul_ne_zero he hg) hQ
    rw [e₁] at h₀
    have p₁ : 0 < (env "d") + (env "e") * v := lt_of_le_of_ne k₁.1 (Ne.symm (left_ne_zero_of_mul
        (right_ne_zero_of_mul h₀)))
    have p₂ : 0 < (env "f") + (env "g") * v := lt_of_le_of_ne k₁.2.1 (Ne.symm (right_ne_zero_of_mul
        (right_ne_zero_of_mul h₀)))
    have s₁ := Real.sqrt_pos.2 p₁
    have s₂ := Real.sqrt_pos.2 p₂
    have q₁ := Real.sq_sqrt p₁.le
    have q₂ := Real.sq_sqrt p₂.le
    have eD : (env "e") * √((env "f") + (env "g") * v) ^ 2 - (env "g") * √((env "d") +
        (env "e") * v) ^ 2 = (env "e") * (env "f") - (env "d") * (env "g") := by rw [q₁, q₂]; ring
    have hD' : (env "e") * (env "f") - (env "d") * (env "g") ≠ 0 := fun h => hD
        (by linear_combination h)
    have hd := ((hasStrictDerivAt_affine (env "d") (env "e") v).sqrt p₁.ne').fun_mul
      (show HasStrictDerivAt (fun v => (√((env "f") + (env "g") * v))⁻¹) (-(√((env "f") +
          (env "g") * v) ^ 2)⁻¹ * ((env "g") / (2 * √((env "f") + (env "g") * v)))) v from
        (hasStrictDerivAt_inv s₂.ne').comp v ((hasStrictDerivAt_affine (env "f")
            (env "g") v).sqrt p₂.ne'))
    have eQ : (env "A") + (env "B") * v + (env "C") * v ^ 2 =
        (env "C") * (√((env "d") + (env "e") * v) ^ 2 * √((env "f") + (env "g") * v) ^ 2) *
            ((env "e") * (env "g"))⁻¹ := by
      rw [q₁, q₂, ← e₁]; field_simp
    refine ⟨k₁, fun E hE hx => ?_, ⟨⟨k₂, k₃⟩, (mul_pos s₁ (inv_pos.2 s₂)).ne'⟩, _,
      hd.congr_deriv (g' := ((env "e") * √((env "f") + (env "g") * v) ^ 2 -
          (env "g") * √((env "d") + (env "e") * v) ^ 2) *
        (2 * √((env "d") + (env "e") * v) * √((env "f") + (env "g") * v) ^ 3)⁻¹)
            (by field_simp; ring), ?_, ?_⟩
    · rw [hE "C" (by decide) (by decide), hE "d" (by decide) (by decide), hE "e" (by decide)
        (by decide), hE "f" (by decide) (by decide), hE "g" (by decide) (by decide)]
      exact ⟨mul_ne_zero hC fun h => hD' (by linear_combination h), by ring_nf⟩
    · rw [eD]
      exact mul_ne_zero hD' (inv_ne_zero (by positivity))
    · rw [eD, eQ]
      generalize √((env "d") + (env "e") * v) = S at s₁ ⊢
      generalize √((env "f") + (env "g") * v) = S' at s₂ ⊢
      generalize (env "e") * (env "f") - (env "d") * (env "g") = D at hD' ⊢
      generalize ((env "a") + (env "b") * FieldInterpretation.real.ln ((env "c") * (S * S'⁻¹))) ^ (env "n") = T
      field_simp

end OSR.Rubi
