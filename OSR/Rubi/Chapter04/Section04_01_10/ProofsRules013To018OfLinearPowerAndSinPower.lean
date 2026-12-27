module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules009To032
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ExponentialForm
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated.heads rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated.heads rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_10Rule018LinearPowerTimesSinPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule018LinearPowerTimesSinPowerReduction.conditions rubi04_01_10Rule018LinearPowerTimesSinPowerReduction.body rubi04_01_10Rule018LinearPowerTimesSinPowerReduction.result rubi04_01_10Rule018LinearPowerTimesSinPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_10Rule018LinearPowerTimesSinPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_10Rule018LinearPowerTimesSinPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2, Ho3, H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := I.sin (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (rfl)
  have hp2 := L.shift (v := c + d * x) (e := m + 1) (r := P.pow (c + d * x) m *
      (c + d * x)) 1 1 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * x) (e := m + 1 + -1) (r := P.pow (c + d * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hz1 : I.sin (e + f * x) ^ (k1 - 1) = I.sin (e + f * x) ^ k1 * (I.sin (e + f * x))⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := I.sin (e + f * x)) (e := (k1 : 𝕜) + -1) (r := I.sin
      (e + f * x) ^ k1 * (I.sin (e + f * x))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hp5 := L.pow_eq_of_zpow_eq (v := I.sin (e + f * x)) (e := (k1 : 𝕜) + -1 * 1) (r := I.sin
      (e + f * x) ^ k1 * (I.sin (e + f * x))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho3 Ho3
      (by push_cast; linear_combination -h)
  have hn2 : d * (m + 1) ≠ 0 := by
    rw [show d * (m + 1) = d * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn1)
  refine ⟨⟨hp2.1, hp5.1⟩, ⟨⟨⟨hp2.1, hp1.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * x) m = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_10Rule018LinearPowerTimesSinPowerReduction_holds_real : rubi04_01_10Rule018LinearPowerTimesSinPowerReduction.HoldsForAllExponents .real := rubi04_01_10Rule018LinearPowerTimesSinPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_10Rule018LinearPowerTimesSinPowerReduction_holds_complex : rubi04_01_10Rule018LinearPowerTimesSinPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_10Rule018LinearPowerTimesSinPowerReduction_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_10Rule013LinearPowerTimesSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_10Rule013LinearPowerTimesSinExpansion.withImaginaryVariable "ι").conditions (rubi04_01_10Rule013LinearPowerTimesSinExpansion.withImaginaryVariable "ι").body (rubi04_01_10Rule013LinearPowerTimesSinExpansion.withImaginaryVariable "ι").result (rubi04_01_10Rule013LinearPowerTimesSinExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_10Rule013LinearPowerTimesSinExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_10Rule013LinearPowerTimesSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * x) m * ι) / 2) (H.exp_neg hq1 (v := -1 * ι * (e + f * x)) (u := e + f * x) (by ring)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * x) m * ι)) / 2) (H.exp hq1 (v := ι * (e + f * x)) (u := e + f * x) (by ring)) ?_
  refine eq_of_eq_add_mul_sub (-(P.pow (c + d * x) m * I.sin (e + f * x))) hq1 ?_
  ring

theorem rubi04_01_10Rule013LinearPowerTimesSinExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule013LinearPowerTimesSinExpansion.heads rubi04_01_10Rule013LinearPowerTimesSinExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule013LinearPowerTimesSinExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_10Rule013LinearPowerTimesSinExpansion.heads]) rubi04_01_10Rule013LinearPowerTimesSinExpansion (by decide) (by decide)
      (rubi04_01_10Rule013LinearPowerTimesSinExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
set_option linter.unusedSimpArgs false

private theorem rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (H : EulerFormulaLaw I) (Q : I.cos (I.pi * 2⁻¹) = 0 ∧ I.sin (I.pi * 2⁻¹) = 1) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").conditions (rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").body (rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").result (rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "k" = k, env "f" = f, env "fz" = fz, env "ι" = ι at *
  have hι : ι ^ 2 = -1 := by tauto
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + k * I.pi + f * (fz * ι) * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  let Y := I.exp (-(ι * I.pi * (k - 2⁻¹))) * I.exp (-(ι * e) + f * fz * x)
  let Z := I.exp (-(2 * ι * k * I.pi)) * I.exp (2 * (-(ι * e) + f * fz * x))
  have hq : I.exp (ι * (I.pi * 2⁻¹)) = ι := by
    rw [H.exp hι (u := I.pi * 2⁻¹) rfl, Q.1, Q.2]
    ring
  have hy : Y = ι * X0⁻¹ := by
    dsimp [Y]
    rw [← L.fn.exp_add, show (-(ι * I.pi * (k - 2⁻¹))) + (-(ι * e) + f * fz * x) =
      (ι * (I.pi * 2⁻¹)) + (-1 : ℤ) * (ι * (e + k * I.pi + f * (fz * ι) * x)) by push_cast; ring_nf; linear_combination (f * fz * x) * hι,
      L.fn.exp_add, hq, E0.exp _ _ rfl]
    simp
  have hz : Z = (X0⁻¹) ^ 2 := by
    dsimp [Z]
    rw [E0.exp_mul L (-2) _ _ (by push_cast; ring_nf; linear_combination (2 * f * fz * x) * hι)]
    simp [zpow_neg, inv_pow]
  have hs : 2 * Y * I.sin (e + k * I.pi + f * (fz * ι) * x) = 1 - Z := by
    rw [hy, hz, E0.sin _ rfl]
    field_simp
    ring_nf
    rw [hι]
    ring
  have hY0 : Y ≠ 0 := mul_ne_zero (L.fn.exp_ne _) (L.fn.exp_ne _)
  simp only [zero_add] at hF ⊢
  have hD : b + 2 * (a * Y) - b * Z = 2 * Y * (a + b * I.sin (e + k * I.pi + f * (fz * ι) * x)) := by
    linear_combination -b * hs
  have h : (P.powDefined (c + d * x) m ∧ b + 2 * (a * Y) - b * Z ≠ 0) ∧
    2 * (P.pow (c + d * x) m * (Y * (b + 2 * (a * Y) - b * Z)⁻¹)) =
      P.pow (c + d * x) m * (a + b * I.sin (e + k * I.pi + f * (fz * ι) * x))⁻¹ := by
    rw [hD]
    refine ⟨⟨hF.1, mul_ne_zero (mul_ne_zero two_ne_zero hY0) hF.2⟩, ?_⟩
    field_simp
  simpa only [Y, Z, mul_assoc] using h

/-- Instance: `a = 2`, `b = c = d = f = k = m = 1`, `e = 0`, `fz = 1`, near `x = 0`. -/
theorem rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting.heads rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting.heads]) rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting (by decide)
      (by decide) (rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (by change Complex.cos ((Real.pi : ℂ) * 2⁻¹) = 0 ∧ Complex.sin ((Real.pi : ℂ) * 2⁻¹) = 1; simpa [div_eq_mul_inv] using And.intro Complex.cos_pi_div_two Complex.sin_pi_div_two))⟩


private theorem rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (H : EulerFormulaLaw I) (Q : I.cos (I.pi * 2⁻¹) = 0 ∧ I.sin (I.pi * 2⁻¹) = 1) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").conditions (rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").body (rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").result (rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "k" = k, env "f" = f, env "ι" = ι at *
  have hι : ι ^ 2 = -1 := by tauto
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + k * I.pi + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  let Y := I.exp (ι * I.pi * (k - 2⁻¹)) * I.exp (ι * (e + f * x))
  let Z := I.exp (2 * ι * k * I.pi) * I.exp (2 * ι * (e + f * x))
  have hq : I.exp (-(ι * (I.pi * 2⁻¹))) = -ι := by
    rw [H.exp_neg hι (u := I.pi * 2⁻¹) rfl, Q.1, Q.2]
    ring
  have hy : Y = -ι * X0 := by
    dsimp [Y]
    rw [← L.fn.exp_add, show (ι * I.pi * (k - 2⁻¹)) + (ι * (e + f * x)) =
      (-(ι * (I.pi * 2⁻¹))) + (1 : ℤ) * (ι * (e + k * I.pi + f * x)) by push_cast; ring,
      L.fn.exp_add, hq, E0.exp _ _ rfl]
    simp
  have hz : Z = X0 ^ 2 := by
    dsimp [Z]
    rw [E0.exp_mul L (2) _ _ (by push_cast; ring)]
    simp [zpow_neg, inv_pow]
  have hs : 2 * Y * I.sin (e + k * I.pi + f * x) = 1 - Z := by
    rw [hy, hz, E0.sin _ rfl]
    field_simp
    ring_nf
    rw [hι]
    ring
  have hY0 : Y ≠ 0 := mul_ne_zero (L.fn.exp_ne _) (L.fn.exp_ne _)

  have hD : b + 2 * (a * Y) - b * Z = 2 * Y * (a + b * I.sin (e + k * I.pi + f * x)) := by
    linear_combination -b * hs
  have h : (P.powDefined (c + d * x) m ∧ b + 2 * (a * Y) - b * Z ≠ 0) ∧
    2 * (P.pow (c + d * x) m * (Y * (b + 2 * (a * Y) - b * Z)⁻¹)) =
      P.pow (c + d * x) m * (a + b * I.sin (e + k * I.pi + f * x))⁻¹ := by
    rw [hD]
    refine ⟨⟨hF.1, mul_ne_zero (mul_ne_zero two_ne_zero hY0) hF.2⟩, ?_⟩
    field_simp
  simpa only [Y, Z, mul_assoc] using h

/-- Instance: `a = 2`, `b = c = d = f = k = m = 1`, `e = 0`, near `x = 0`. -/
theorem rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting.heads rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting.heads]) rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting (by decide)
      (by decide) (rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (by change Complex.cos ((Real.pi : ℂ) * 2⁻¹) = 0 ∧ Complex.sin ((Real.pi : ℂ) * 2⁻¹) = 1; simpa [div_eq_mul_inv] using And.intro Complex.cos_pi_div_two Complex.sin_pi_div_two))⟩

end

end OSR.Rubi
