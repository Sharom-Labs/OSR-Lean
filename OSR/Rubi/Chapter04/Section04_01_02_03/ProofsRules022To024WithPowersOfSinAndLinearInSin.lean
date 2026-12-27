module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules001To036
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution.heads rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution.heads], fun E _ => real_trig_substitution_holds_away_from_zeros_withHeadInterpretation (a := "e") (b := "f") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 5)
      rfl))
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 7)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
    have hm : ¬ ∃ k : ℤ, env "m" = k := RealRule.not_int_of_sub_half_int (by
      simpa [evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using RealRule.exists_int_eval_eq_of_condition (H₀ _
        (List.mem_of_getElem? (i := 3) rfl)))
    refine ⟨hf₀, fun σ => env "a" * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f" * v), fun
      v hc hF => ?_⟩
    dsimp only [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := RealRule.pos_of_not_int hm
      hF.1.2
    obtain ⟨ha, x₂, x₃⟩ := RealRule.conjugate_pos_of_add_mul_sin_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_mul_sqrt_eq_abs x₁ x₃
    rw [s₀, RealRule.rpow_sub_half_eq_div_sqrt x₁]
    refine ⟨fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [mul_comm (√(env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v))), t]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      exact s₂.symm
    · skip
      generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize (env "g" * Real.sin (env "e" + env "f" * v)) ^ env "p" = B at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize √(env "a" + env "b" * Real.sin (env "e" + env "f" * v)) = X at *
      generalize √(env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v)) = Y at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination (B * M * T) * t - (B * M * T * env "a" * A) * s₂⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting.result rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b, env "m" = m,
      env "c" = c, env "d" = d, env "n" = n at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : c + d * I.sin (e + f * x) = a * c * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹ := by
    have hb : b ≠ 0 := by tauto
    have h₁ : b * c + a * d = 0 := by tauto
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    have h₃ : b * d + a * c = 0 := by
      refine (mul_eq_zero.1 (?_ : b * (b * d + a * c) = 0)).resolve_left hb
      linear_combination a * h₁ - d * h₂
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) * h₁ + I.sin (e + f * x) ^ 2 * h₃ - a * c * L.fn.sq
        (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, hq2, hq3, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain rfl : p = (-1) * 2 * (k1 : 𝕜) := by linear_combination hq3
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : I.sin (e + f * x) ^ (-(2 * k1)) = ((I.sin (e + f * x) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n :=
      k1) (L.pow.ne_zero _ _ H9) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (e + f * x)) (e := (-1) * 2 * (k1 : 𝕜)) (r := ((I.sin
      (e + f * x) ^ k1) ^ 2)⁻¹) (-(2 * k1)) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hz2 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H3 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn1 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = I.cos
        (e + f * x) * (-(a ^ 2 * I.cos (e + f * x) * d) / (b * (a + b * I.sin (e + f * x)))) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
          h, zero_mul])
  have hz3 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : (a + b * I.sin (e + f * x)) ^ (-k1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * d ^ k1 * (a ^ k1) ^ 2 * (I.cos
      (e + f * x) ^ k1) ^ 2 * (b ^ k1)⁻¹ * ((a + b * I.sin (e + f * x)) ^ k1)⁻¹) k1
      (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ =
          (-1 : 𝕜) * d * a ^ (2 : ℤ) * I.cos (e + f * x) ^ (2 : ℤ) * b ^ (-1 : ℤ) * (a + b * I.sin
          (e + f * x)) ^ (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow, mul_zpow, mul_zpow, ← zpow_mul a, ← zpow_mul
            (I.cos (e + f * x)), ← zpow_mul b, ← zpow_mul (a + b * I.sin (e + f * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4, hz5])
  have hp3 := L.pow_eq_of_zpow_eq (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (H3)
      (by push_cast; ring) (rfl)
  have hp4 := L.pow_eq_of_zpow_eq (v := -(a * d) / b) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * a ^ k1 * d ^ k1 *
      (b ^ k1)⁻¹) k1 (H6)
      (by push_cast; ring) (by
      rw [show -(a * d) / b = (-1 : 𝕜) * a * d * b ^ (-1 : ℤ) by
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
            mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b,
            show (-1 : ℤ) * k1 = -k1 by ring, hz4])
  have hn2 : I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ ≠ 0 := by
    rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ = (I.sin (e + f * x)) / (I.cos
        (e + f * x)) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1)]
    exact div_ne_zero ((L.pow.ne_zero _ _ H9)) (hn1)
  have hp5 := L.pow_eq_of_zpow_eq (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) (e := (-1) * 2 * (k1 : 𝕜))
      (r := ((I.sin (e + f * x) ^ k1) ^ 2)⁻¹ * (I.cos (e + f * x) ^ k1) ^ 2) (-(2 * k1)) (hn2)
      (by push_cast; ring) (by
      rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ = I.sin (e + f * x) * I.cos (e + f * x) ^
          (-1 : ℤ) by
          generalize I.cos (e + f * x) = X2 at *
          generalize I.sin (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow,
            ← zpow_mul (I.cos (e + f * x)), show (-1 : ℤ) *
            (-(2 * k1)) = 2 * k1 by ring, hz1, hz3])
  have hb1 : (a + b * I.sin (e + f * x)) ^ (-k1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ := hz5
  have hp6 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * (k1 : 𝕜)) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ k1)⁻¹) 1 (-k1) H10 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨(L.fn.tan_of _ hn1), hp5.1⟩, hp6.1⟩, ⟨hp3.1, hp4.1⟩, ?_⟩
  ring

theorem rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting_holds_real : rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex : rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_03Rule023SinPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))) rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.body)
      rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.result rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hn2 : I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2 = I.sin (e + f * x) * I.root (c + d * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (H10) ((L.root_ne_zero H9 H7))
  refine ⟨⟨⟨H8, H9, (L.root_ne_zero H9 H7)⟩, H8, H9, hn2⟩, ?_⟩
  have hx1 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 H7)
  have hs1 := L.root_sq _ H9
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : c = -(d * X1) + X3 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(d * X1) + X3 ^ 2) + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

/-- The zeros of `c + d sin (e + f x)` are isolated, unless this is 0 for all `x`. -/
theorem rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_excluded_points_isolated (C : TrigAndExpLaws I) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.conditions rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.body rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.excluded := by
  intro env hcs t _ e he
  obtain rfl := List.mem_singleton.1 he
  have h1 := hcs _ (List.mem_of_getElem? (i := 0) rfl)
  have h2 := hcs _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, true_and, Int.cast_zero, ne_eq] at h1 h2
  have h : ∀ᶠ v in 𝓝[≠] t, env "c" + env "d" * I.sin (env "e" + env "f" * v) ≠ 0 := by
    by_cases hd : env "d" = 0
    · exact .of_forall fun v => by rw [hd, zero_mul, add_zero]; tauto
    by_cases hf : env "f" = 0
    · exact .of_forall fun v => by rw [hf, zero_mul, add_zero]; tauto
    exact C.eventually_add_mul_sin_linear_ne_zero _ _ hd hf t
  refine h.mono fun v hv => ⟨by simp [DefinedWithPowers], ?_⟩
  simpa [evalWithPowers] using hv

theorem rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.heads rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.heads], fun E _ => ⟨rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_excluded_points_isolated (TrigAndExpLaws.realWithHeads E),
    (rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _⟩⟩

theorem rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.heads rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion.heads], fun E _ => ⟨rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_excluded_points_isolated (TrigAndExpLaws.complexWithHeads E),
    (rubi04_01_02_03Rule022TwoSqrtsOfLinearInSinOverSinExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _⟩⟩

end

end OSR.Rubi
