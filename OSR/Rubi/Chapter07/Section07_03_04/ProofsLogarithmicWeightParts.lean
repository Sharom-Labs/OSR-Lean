module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules109To127WithPowersOfQuadraticBinomial
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Integrate by parts with the linked quadratic and the nonzero divisor of the raised power. -/
def rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor : CalculusRule :=
  { rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction with
    id := "integration.rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d"))
        (.app2 .add (.var "p") (.int 1))) (.int 0),
      .ne (.var "g") (.int 0)]
    description := "Integrate the log weight by parts with a defined nonzero reduction divisor" }

def rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor.heads : List HeadSemantics := []

private theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor.conditions rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor.body rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor.result rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor.integrals :=
        by
  refine L.reduction_holds (derivative% rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "f" = f, env "g" = g,
      env "d" = d, env "e" = e at *
  obtain ⟨hq1, hn3, _⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp2 : P.powDefined (a + b * I.fn .arctanh (variableC * x)) (p + 1) :=
    L.pow.defined_of_eq_add_int 1 H8 (by push_cast; ring)
  rw [show p + 1 + -1 = p by ring]
  have hn7 : p + 1 ≠ 0 := right_ne_zero_of_mul hn3
  refine ⟨⟨⟨H7, hp2⟩, (lc.ln_ne _ H9)⟩, ⟨⟨⟨⟨⟨H7, hp2⟩, H9⟩, hn3⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H7 rfl, fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn6 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : f + g * x ≠ 0 := (lc.ln_ne _ H9)
  rw [L.pow.pow_add_one p (L.pow.ne_zero _ _ H8)]
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.ln (f + g * x) = X3 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : f + g * x = D2 at *
  generalize eD3 : p + 1 = D3 at *
  generalize eD4 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D4 at *
  have hbc := left_ne_zero_of_mul (left_ne_zero_of_mul hn3)
  have hb := left_ne_zero_of_mul hbc
  have hc0 := right_ne_zero_of_mul hbc
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hn3)
  field_simp [hb, hc0, hd, hn7]
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor.heads], fun E _ =>
    rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

/-- Integrate by parts with the linked quadratic and the nonzero divisor of the raised power. -/
def rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor : CalculusRule :=
  { rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01 with
    result := rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor.result
    id := "integration.rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d"))
        (.app2 .add (.var "p") (.int 1))) (.int 0),
      .ne (.var "g") (.int 0)]
    description := "Integrate the log weight by parts with a defined nonzero reduction divisor" }

def rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor.heads : List HeadSemantics := []

private theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor.conditions
        rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor.body rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor.result
        rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor.integrals :=
  rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor_holds_of_laws L lc ic

theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor.heads], fun E _ =>
    rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor_holds_of_laws (InterpretationLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01WithNonzeroLogReductionDivisor_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E)
        (LogDerivativeLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

/-- Integrate by parts with the linked quadratic and the nonzero divisor of the raised power. -/
def rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor : CalculusRule :=
  { rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopy with
    result := rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor.result
    id := "integration.rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d"))
        (.app2 .add (.var "p") (.int 1))) (.int 0),
      .ne (.var "g") (.int 0)]
    description := "Integrate the log weight by parts with a defined nonzero reduction divisor" }

def rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor.heads : List HeadSemantics := []

private theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor.conditions rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor.body
        rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor.result rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor.integrals :=
  rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionWithNonzeroLogReductionDivisor_holds_of_laws L lc ic

theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor.heads], fun E _ =>
    rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor.heads rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_03_04Rule127PowerOfLinearInArctanhTimesLogOfLinearOverQuadraticBinomialReductionListCopyWithNonzeroLogReductionDivisor_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

end

end OSR.Rubi
