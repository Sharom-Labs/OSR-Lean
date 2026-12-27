module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_01.StatedRules001To026
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting.conditions rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting.body rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting.result rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "a" = a, env "b" = b, env "n" = n, env "B" = B, env "n1" = n1,
      env "C" = C, env "n2" = n2 at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨rfl, rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := I.cos (a + b * x)) (e := n + 1) (r := P.pow (I.cos
      (a + b * x)) n * I.cos (a + b * x)) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.cos (a + b * x)) (e := n + 2) (r := P.pow (I.cos
      (a + b * x)) n * I.cos (a + b * x) ^ 2) 1 2 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨H8, ?_⟩
  ring

theorem rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting.heads rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting.heads], fun E _ => rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting.heads rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting.heads], fun E _ => rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
