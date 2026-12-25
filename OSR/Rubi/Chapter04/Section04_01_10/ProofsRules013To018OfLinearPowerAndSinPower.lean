module

public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules009To032
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated.heads rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated.heads rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluated .complex :=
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

theorem rubi04_01_10Rule018LinearPowerTimesSinPowerReduction_holds_complex : rubi04_01_10Rule018LinearPowerTimesSinPowerReduction.HoldsForAllExponents .complex := rubi04_01_10Rule018LinearPowerTimesSinPowerReduction_holds_of_laws InterpretationLaws.complex .complex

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

theorem rubi04_01_10Rule013LinearPowerTimesSinExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule013LinearPowerTimesSinExpansion.heads rubi04_01_10Rule013LinearPowerTimesSinExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule013LinearPowerTimesSinExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_10Rule013LinearPowerTimesSinExpansion.heads]) rubi04_01_10Rule013LinearPowerTimesSinExpansion (by decide) (by decide)
      (rubi04_01_10Rule013LinearPowerTimesSinExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end

end OSR.Rubi
