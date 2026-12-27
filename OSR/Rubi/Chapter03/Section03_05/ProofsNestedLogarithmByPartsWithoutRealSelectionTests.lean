module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045
import Mathlib.Data.String.Basic
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Integrate a nested logarithm by parts without selection tests
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests : CalculusRule :=
  { rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopy with
    id := "integration.rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests"
    conditions := []
    offCutComplex := [] }

def rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests.heads : List HeadSemantics := []

def rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionWithoutRealSelectionTests : CalculusRule :=
  { rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests with
    id := "integration.rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionWithoutRealSelectionTests"
    legacyId := rubi03_05Rule003LogOfPowerOfLogOfXPowerReduction.legacyId
    provenance := rubi03_05Rule003LogOfPowerOfLogOfXPowerReduction.provenance }

def rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionWithoutRealSelectionTests.heads : List HeadSemantics := []

private theorem rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests.conditions rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests.body
        rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests.result rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests.integrals := by
  refine L.reduction_holds (derivative% rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests, rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hp2 := L.shift (v := I.ln (d * P.pow x n)) (e := p + -1) (r := P.pow (I.ln
      (d * P.pow x n)) p * (I.ln (d * P.pow x n))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp2.2, and_true]
  refine ⟨⟨⟨H5, H6⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨H5, H6⟩, H7⟩, H8⟩, fun _ => FunctionHasDerivativeAt.ln lc H6 rfl,
      fun _ => FunctionHasDerivativeAt.ln lc H8 rfl⟩, ?_⟩
  have hx1 : P.pow (I.ln (d * P.pow x n)) p ≠ 0 := (L.pow_ne H7)
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx3 : I.ln (d * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx4 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H8)
  have hd0 := left_ne_zero_of_mul (lc.ln_ne _ H6)
  generalize P.pow x n = X1 at *
  generalize I.ln (d * X1) = X2 at *
  generalize P.pow X2 p = X3 at *
  generalize I.ln (c * X3) = X4 at *
  field_simp
  ring

theorem rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests.heads rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests.heads], fun E _ =>
    rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionWithoutRealSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionWithoutRealSelectionTests.heads rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionWithoutRealSelectionTests .real :=
  rubi03_05Rule003LogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests_holds_real

def rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests : CalculusRule :=
  { rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopy with
    id := "integration.rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests"
    conditions := [.ne (.var "m") (.int (-1))]
    offCutComplex := [] }

def rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests.heads : List HeadSemantics := []

def rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionWithoutRealSelectionTests : CalculusRule :=
  { rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests with
    id := "integration.rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionWithoutRealSelectionTests"
    legacyId := rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReduction.legacyId
    provenance := rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReduction.provenance }

def rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionWithoutRealSelectionTests.heads : List HeadSemantics := []

private theorem rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests.conditions rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests.body
        rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests.result rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests.integrals := by
  refine L.reduction_holds (derivative% rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests, rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "n" = n, env "p" = p at *
  obtain ⟨H9, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hp4 := L.shift (v := I.ln (d * P.pow x n)) (e := p + -1) (r := P.pow (I.ln
      (d * P.pow x n)) p * (I.ln (d * P.pow x n))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 hc) (by linear_combination h)
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (left_ne_zero_of_mul (L.pow.ne_zero _ _ H9)) hn1
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨H9, ⟨H10, H11⟩, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp1.1, ⟨⟨H10, H11⟩, H12⟩, H13⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H11 rfl, fun _ => FunctionHasDerivativeAt.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (I.ln (d * P.pow x n)) p ≠ 0 := (L.pow_ne H12)
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H10)
  have hx3 : I.ln (d * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H13)
  have hd0 := left_ne_zero_of_mul (lc.ln_ne _ H11)
  have he0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H9)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (d * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.ln (c * X4) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests.heads rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests.heads], fun E _ =>
    rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionWithoutRealSelectionTests_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionWithoutRealSelectionTests.heads rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionWithoutRealSelectionTests .real :=
  rubi03_05Rule005XPowerTimesLinearInLogOfPowerOfLogOfXPowerReductionListCopyWithoutRealSelectionTests_holds_real

end OSR.Rubi
