module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
public import OSR.Toolkit.CosecantReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.Secant

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_real_integer_exponents_second_proof : rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.Holds .real := by
  refine two_integral_expansion_holds_with_definedness rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.body (rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.integrals[0]!).2 (rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.integrals[1]!).2 (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (by decide) (by decide) ?_
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g1 := hc _ (show rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.conditions[0]! ∈ rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.conditions by simp [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy])
  norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g1
  have g3 := hc _ (show rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.conditions[2]! ∈ rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.conditions by simp [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy])
  norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g3
  have g4 := hc _ (show rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.conditions[1]! ∈ rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.conditions by simp [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy])
  norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g4
  have nonneg : ∀ᶠ v in 𝓝 t, 0 ≤ env "a" + env "b"*RealFunctions.csc (env "e"+env "f"*v) := by
    filter_upwards [hF] with v hv
    norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Defined, eval, FieldInterpretation.real, im] at hv
    tauto
  have hsin : Real.sin (env "e"+env "f"*t) ≠ 0 := by
    have H := hF.self_of_nhds
    norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Defined, eval, FieldInterpretation.real, im] at H
    tauto
  have guard : env "f" ≠ 0 ∨ env "a"+env "b"*RealFunctions.csc (env "e") ≠ 0 := by
    by_cases h0 : env "f" = 0
    · refine Or.inr fun hz => g4.resolve_left (not_not_intro h0) ?_
      rw [h0, zero_mul, add_zero] at hsin
      simp only [RealFunctions.csc] at hz
      field_simp at hz
      linear_combination hz
    · exact Or.inl h0
  have pos := Toolkit.csc_radicand_pos g1 guard hsin nonneg
  have hpos : ∀ᶠ v in 𝓝 t, 0 < env "a" + env "b"*RealFunctions.csc (env "e"+env "f"*v) := by
    have hr : ContinuousAt (fun v : ℝ => env "a" + env "b"*RealFunctions.csc (env "e"+env "f"*v)) t := by
      simp only [RealFunctions.csc, one_div]
      fun_prop (disch := assumption)
    exact hr.tendsto.eventually (eventually_gt_nhds pos)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Defined, eval, FieldInterpretation.real, im]; assumption
  · norm_num [Defined, eval, FieldInterpretation.real, im]; assumption
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Defined, eval, FieldInterpretation.real, im] at hv ⊢
    tauto
  · filter_upwards [hF, hpos] with v hv hp
    have hroot := (Real.sqrt_pos.2 hp).ne'
    norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Defined, eval, FieldInterpretation.real, im] at hv ⊢
    tauto
  · have hd := hF.self_of_nhds
    norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, Defined, eval, FieldInterpretation.real, im] at hd
    repeat' casesm* _ ∧ _
    have hroot := (Real.sqrt_pos.2 pos).ne'
    have hsquare := Real.sq_sqrt pos.le
    norm_num [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, eval, FieldInterpretation.real, im]
    generalize RealFunctions.csc (env "e"+env "f"*t) = S at *
    generalize Real.sqrt (env "a"+env "b"*S) = R at *
    have hn : env "c"+S*env "d" ≠ 0 := by rwa [mul_comm S]
    field_simp [*]
    grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction.conditions rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction.body rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction.result rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, Hg1, Ho1, ⟨k2, hi1⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have hn1 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜)) (r :=
      (-1 : 𝕜) ^ k1 * d ^ k1 * (a - b * I.fn .csc (e + f * x)) ^ k1 * (b ^ k1)⁻¹) k1
      (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
          (e + f * x)) * b ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hz2 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (by norm_num) 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : (a - b * I.fn .csc (e + f * x)) ^ (k1 - 1) = (a - b * I.fn .csc (e + f * x)) ^ k1 *
      (a - b * I.fn .csc (e + f * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : b ^ (1 - k1) = (b ^ k1)⁻¹ * b := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 1 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) + -1 * 1)
      (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((a - b * I.fn .csc (e + f * x)) ^ k1 *
      (a - b * I.fn .csc (e + f * x))⁻¹) * ((b ^ k1)⁻¹ * b)) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
          (e + f * x)) * b ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 - 1) = 1 - k1 by ring, hz2, hz3, hz4, hz5])
  have hp3 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := (k2 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.fn .csc (e + f * x))⁻¹) 1
      (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hz6 : (-1 : 𝕜) ^ (k1 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (by norm_num) 1 (-2) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz7 : d ^ (k1 - 2) = d ^ k1 * (d ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 1 (-2) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz8 : (a - b * I.fn .csc (e + f * x)) ^ (k1 - 2) = (a - b * I.fn .csc (e + f * x)) ^ k1 *
      ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-2) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz9 : b ^ (2 - k1) = (b ^ k1)⁻¹ * b ^ 2 := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 2 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e :=
      (k1 : 𝕜) + -1 * 1 + -1) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ 2)⁻¹ * (d ^ k1 * (d ^ 2)⁻¹) *
      ((a - b * I.fn .csc (e + f * x)) ^ k1 * ((a - b * I.fn .csc (e + f * x)) ^ 2)⁻¹) *
      ((b ^ k1)⁻¹ * b ^ 2)) (k1 - 2) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (by
      rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (-1 : 𝕜) * d * (a - b * I.fn .csc
          (e + f * x)) * b ^ (-1 : ℤ) by
          (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow,
            mul_zpow, ← zpow_mul b, show (-1 : ℤ) * (k1 - 2) = 2 - k1 by ring, hz6, hz7, hz8, hz9])
  have hp5 := L.shift (v := a + b * I.fn .csc (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.fn .csc (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.fn .csc (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * f * (2 * ((k2 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show b * f * (2 * ((k2 : 𝕜) / 2) + 1) = b * f * ((k2 : 𝕜) + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (H3) (H1)) (hn2)
  have hn4 : b * (2 * ((k2 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show b * (2 * ((k2 : 𝕜) / 2) + 1) = b * ((k2 : 𝕜) + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (H3) (hn2)
  refine ⟨⟨⟨H10, H10, hp5.1⟩, H10, hp2.1⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H10, H9⟩, H10,
      hp2.1⟩, hn3⟩, hn4⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H10 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H10 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .csc (e + f * x)) ((k2 : 𝕜) / 2) * (-1 : 𝕜) ^ k1 *
      (a - b * I.fn .csc (e + f * x)) ^ k1 * d ^ k1 * a ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc
      (e + f * x) * (k1 : 𝕜) + a * b * I.fn .csc (e + f * x) * (k2 : 𝕜) + 2 * a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * (k1 : 𝕜) - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2 * (k2 : 𝕜)))) / (b ^ k1 * b * ((k2 : 𝕜) + 1) * (a + b * I.fn .csc
      (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2)) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H7)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .csc (e + f * x)) ((k2 : 𝕜) / 2) * (-1 : 𝕜) ^ k1 *
      (a - b * I.fn .csc (e + f * x)) ^ k1 * d ^ k1 * I.fn .csc (e + f * x) ^ 2 *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * (k1 : 𝕜) + a * b * I.fn .csc (e + f * x) *
      (k2 : 𝕜) + 2 * a * b * I.fn .csc (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 *
      (k1 : 𝕜) - b ^ 2 * I.fn .csc (e + f * x) ^ 2 * (k2 : 𝕜)))) / (b ^ k1 * b * ((k2 : 𝕜) + 1) *
      (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : a + b * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : 2 * ((k2 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  rw [show (k2 : 𝕜) + 1 = 2 * ((k2 : 𝕜) / 2) + 1 by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k2 : 𝕜) / 2) = X2 at *
  generalize (-1 : 𝕜) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize (a - b * X1) ^ k1 = X5 at *
  generalize b ^ k1 = X6 at *
  generalize I.fn .cot (e + f * x) = X7 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : a - b * X1 = D2 at *
  generalize eD3 : 2 * ((k2 : 𝕜) / 2) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction_holds_real : rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction.HoldsForAllExponents .real := rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction_holds_complex : rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule008CscTimesTwoPowersOfLinearInCscReduction_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.conditions rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.body rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.result rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H4, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H4 hn3 (L.fn.csc_ne _ H9)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn7 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H13 (by linear_combination h)
  have hn8 : I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x)) = I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + I.fn .csc (e + f * x) * d) by ring]
    exact mul_ne_zero ((L.root_ne_zero H11 hn5)) (hn7)
  refine ⟨⟨⟨H12, ⟨H12, H11⟩, (L.root_ne_zero H11 hn5)⟩, H12, ⟨⟨H12, H11⟩, H12⟩, hn8⟩, ⟨H8, H8⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn5)
  have hs1 := L.root_sq _ H11
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_real : rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.HoldsForAllExponents .real := rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_complex : rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Toolkit

theorem rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_real_integer_exponents : rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy.Holds .real := rubi04_05_02_02Rule020CscTimesSqrtOfLinearInCscOverLinearInCscExpansionListCopy_holds_real_integer_exponents_second_proof

end

end OSR.Rubi
