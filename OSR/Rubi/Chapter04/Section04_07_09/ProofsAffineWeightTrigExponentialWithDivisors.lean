module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules003To104
public import OSR.Toolkit.ImaginaryVariable
import Mathlib.Data.String.Basic
import OSR.Toolkit.ExponentialForm
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Affine-weight trigonometric recurrences in exponential coordinates -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Retain the factorization and the divisors in the printed recurrence. -/
def rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction with
  id := "integration.rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:3"
  conditions := [.ne (.var "m") (.int (-1)), .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withImaginaryVariable "ι").body (rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withImaginaryVariable "ι").result
      (rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors, rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, hm, hab, f0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have b0 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb, pow_eq_zero_iff] using hab
    simp [ha, hb] at hW
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [s0] at hW
  have D1 : (a - ι * b * X0) ^ 2 = (-2 * ι * b * X0) * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹)) := by field_simp; linear_combination hab + (b ^ 2) * hι
  have D2 : a - ι * b * X0 ≠ 0 := fun h => mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) ι0) b0) X00) hW (by rw [← D1, h]; ring)
  have W2 : (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹))⁻¹ = (-2 * ι * b * X0) * ((a - ι * b * X0) ^ 2)⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) ι0) b0) X00)]
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D2⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  first
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads, rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction.heads]) rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors (by decide)
      (by decide) (rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

/-- Retain the factorization and the divisors in the printed recurrence. -/
def rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors : CalculusRule := { rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction with
  id := "integration.rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:4"
  conditions := [.ne (.var "m") (.int (-1)), .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withImaginaryVariable "ι").body (rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withImaginaryVariable "ι").result
      (rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors, rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, hm, hab, f0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have b0 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb, pow_eq_zero_iff] using hab
    simp [ha, hb] at hW
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [c0] at hW
  have D1 : (a + b * X0) ^ 2 = (2 * b * X0) * (a + b * ((X0 + X0⁻¹) * 2⁻¹)) := by field_simp; linear_combination hab
  have D2 : a + b * X0 ≠ 0 := fun h => mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) X00) hW (by rw [← D1, h]; ring)
  have W2 : (a + b * ((X0 + X0⁻¹) * 2⁻¹))⁻¹ = (2 * b * X0) * ((a + b * X0) ^ 2)⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero two_ne_zero b0) X00)]
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨hP, D2⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  first
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads, rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction.heads]) rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors (by decide)
      (by decide) (rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

/-- Retain the factorization and the divisors in the printed recurrence. -/
def rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction with
  id := "integration.rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:5"
  conditions := [.ne (.var "m") (.int (-1)), .eq (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 2)),
    .ne (.var "f") (.int 0), .ne (.var "b") (.int 0)] }

noncomputable def rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withImaginaryVariable "ι").body (rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withImaginaryVariable "ι").result
      (rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors, rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, hm, hr, f0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [s0] at hW
  have hR := L.root_sq _ hr
  generalize I.root (a ^ 2 - b ^ 2) 2 = R at *
  have D1 : (a - R - ι * b * X0) * (a + R - ι * b * X0) = (-2 * ι * b * X0) * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹)) := by field_simp; grind
  have D2 := left_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) ι0) b0) X00) hW)
  have D3 := right_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) ι0) b0) X00) hW)
  have W2 : (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹))⁻¹ = (-2 * ι * b * X0) * ((a - R - ι * b * X0) * (a + R - ι * b * X0))⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) ι0) b0) X00)]
  obtain ⟨u, hu⟩ : ∃ u, a - R - ι * b * X0 = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, a + R - ι * b * X0 = v := ⟨_, rfl⟩
  have key : b * X0 * (u + v) - ι * u * v = -ι * b ^ 2 * (X0 ^ 2 + 1) := by rw [← hu, ← hv]; linear_combination (-X0 ^ 2 * b ^ 2 * ι + 2 * X0 * a * b) * hι + ι * hR
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨⟨hP, hr, D2⟩, hP, hr, D3⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  rw [hu] at D2 ⊢
  rw [hv] at D3 ⊢
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  linear_combination Y * key

theorem rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads, rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction.heads]) rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors (by decide)
      (by decide) (rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

open OSR.Calculus in
/-- `rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisorsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withConstantsOffCut with id := "integration.rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisorsWithConstantsOffCut" }

/-- The heads of `rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisorsWithConstantsOffCut`. -/
noncomputable def rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisorsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads

theorem rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisorsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisorsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisorsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads] <;> decide) rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors_holds_off_all_cuts

/-- Retain the factorization and the divisors in the printed recurrence. -/
def rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors : CalculusRule := { rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction with
  id := "integration.rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:6"
  conditions := [.ne (.var "m") (.int (-1)), .eq (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 2)),
    .ne (.var "f") (.int 0), .ne (.var "b") (.int 0)] }

noncomputable def rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withImaginaryVariable "ι").body (rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withImaginaryVariable "ι").result
      (rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors, rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, hm, hr, f0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [c0] at hW
  have hR := L.root_sq _ hr
  generalize I.root (a ^ 2 - b ^ 2) 2 = R at *
  have D1 : (a - R + b * X0) * (a + R + b * X0) = (2 * b * X0) * (a + b * ((X0 + X0⁻¹) * 2⁻¹)) := by field_simp; grind
  have D2 := left_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) X00) hW)
  have D3 := right_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) X00) hW)
  have W2 : (a + b * ((X0 + X0⁻¹) * 2⁻¹))⁻¹ = (2 * b * X0) * ((a - R + b * X0) * (a + R + b * X0))⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero two_ne_zero b0) X00)]
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨⟨hP, hr, D2⟩, hP, hr, D3⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  linear_combination -Y * hR

theorem rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads, rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction.heads]) rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors (by decide)
      (by decide) (rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

open OSR.Calculus in
/-- `rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisorsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withConstantsOffCut with id := "integration.rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisorsWithConstantsOffCut" }

/-- The heads of `rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisorsWithConstantsOffCut`. -/
noncomputable def rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisorsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads

theorem rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisorsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisorsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisorsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads] <;> decide) rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors_holds_off_all_cuts

/-- Retain the factorization and the divisors in the printed recurrence. -/
def rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction with
  id := "integration.rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:7"
  conditions := [.ne (.var "m") (.int (-1)), .eq (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)),
    .ne (.var "f") (.int 0), .ne (.var "b") (.int 0)] }

noncomputable def rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withImaginaryVariable "ι").body (rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withImaginaryVariable "ι").result
      (rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors, rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, hm, hr, f0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [s0] at hW
  have hR := L.root_sq _ hr
  generalize I.root (-a ^ 2 + b ^ 2) 2 = R at *
  have D1 : (ι * a - R + b * X0) * (ι * a + R + b * X0) = (2 * ι * b * X0) * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹)) := by field_simp; grind
  have D2 := left_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ι0) b0) X00) hW)
  have D3 := right_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ι0) b0) X00) hW)
  have W2 : (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹))⁻¹ = (2 * ι * b * X0) * ((ι * a - R + b * X0) * (ι * a + R + b * X0))⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ι0) b0) X00)]
  obtain ⟨u, hu⟩ : ∃ u, ι * a - R + b * X0 = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, ι * a + R + b * X0 = v := ⟨_, rfl⟩
  have key : b * X0 * (u + v) - u * v = b ^ 2 * (X0 ^ 2 + 1) := by rw [← hu, ← hv]; grind
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨⟨hP, hr, D2⟩, hP, hr, D3⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  rw [hu] at D2 ⊢
  rw [hv] at D3 ⊢
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  linear_combination Y * key

theorem rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads, rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction.heads]) rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors (by decide)
      (by decide) (rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

open OSR.Calculus in
/-- `rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisorsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.withConstantsOffCut with id := "integration.rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisorsWithConstantsOffCut" }

/-- The heads of `rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisorsWithConstantsOffCut`. -/
noncomputable def rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisorsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads

theorem rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisorsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisorsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisorsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors.heads] <;> decide) rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionWithWrittenDivisors_holds_off_all_cuts

/-- Retain the factorization and the divisors in the printed recurrence. -/
def rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors : CalculusRule := { rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction with
  id := "integration.rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:8"
  conditions := [.ne (.var "m") (.int (-1)), .eq (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)),
    .ne (.var "f") (.int 0), .ne (.var "b") (.int 0)] }

noncomputable def rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withImaginaryVariable "ι").conditions
      (rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withImaginaryVariable "ι").body (rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withImaginaryVariable "ι").result
      (rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors, rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "ι" = ι at *
  obtain ⟨hι, hm, hr, f0, b0⟩ := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (c + d * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (c + d * x) rfl
  have c0 := E0.cos (c + d * x) rfl
  have x0 := E0.exp (1) (ι * (c + d * x)) (by push_cast; ring)
  have m0 : m + 1 ≠ 0 := fun h => hm (by linear_combination h)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  rw [c0] at hW
  have hR := L.root_sq _ hr
  generalize I.root (-a ^ 2 + b ^ 2) 2 = R at *
  have D1 : (ι * a - R + ι * b * X0) * (ι * a + R + ι * b * X0) = (-2 * b * X0) * (a + b * ((X0 + X0⁻¹) * 2⁻¹)) := by field_simp; grind
  have D2 := left_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) b0) X00) hW)
  have D3 := right_ne_zero_of_mul (D1 ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) b0) X00) hW)
  have W2 : (a + b * ((X0 + X0⁻¹) * 2⁻¹))⁻¹ = (-2 * b * X0) * ((ι * a - R + ι * b * X0) * (ι * a + R + ι * b * X0))⁻¹ := by rw [D1, mul_inv, mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 two_ne_zero) b0) X00)]
  obtain ⟨u, hu⟩ : ∃ u, ι * a - R + ι * b * X0 = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, ι * a + R + ι * b * X0 = v := ⟨_, rfl⟩
  have key : b * X0 * (u + v) + ι * u * v = ι * b ^ 2 * (X0 ^ 2 - 1) := by rw [← hu, ← hv]; linear_combination (X0 ^ 2 * b ^ 2 * ι + 2 * X0 * a * b * ι + a ^ 2 * ι) * hι - ι * hR
  rw [add_sub_cancel_right]
  rw [s0, c0, x0]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  refine ⟨⟨⟨hP, hr, D2⟩, hP, hr, D3⟩, ⟨hp, ⟨b0, f0⟩, m0⟩, ?_⟩
  rw [W2]
  rw [hu] at D2 ⊢
  rw [hv] at D3 ⊢
  generalize P.pow (e + f * x) m = Y at *
  field_simp
  linear_combination Y * key

theorem rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads, rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction.heads]) rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors (by decide)
      (by decide) (rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

open OSR.Calculus in
/-- `rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisorsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.withConstantsOffCut with id := "integration.rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisorsWithConstantsOffCut" }

/-- The heads of `rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisorsWithConstantsOffCut`. -/
noncomputable def rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisorsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads

theorem rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisorsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisorsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisorsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors.heads] <;> decide) rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionWithWrittenDivisors_holds_off_all_cuts

end OSR.Rubi
