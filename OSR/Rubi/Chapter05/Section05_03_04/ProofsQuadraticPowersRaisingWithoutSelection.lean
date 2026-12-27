module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules105To120WithPowersOfXAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Raising the inverse-tangent exponent against a quadratic weight -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction with
  id := "integration.rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:105"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.conditions rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.body rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.result rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.integrals :=
        by
  refine L.reduction_holds (derivative% rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions, rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨rfl, hb, hc, hn1⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hd : d ≠ 0 := by
    intro h
    apply L.pow.ne_zero _ _ H8
    simp [h]
  have hp2 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q * (d + c ^ 2 * d * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H7 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := x) (e := m + -1 * 1) (r := P.pow x m * x⁻¹) 1 (-1) H7 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H7 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn2 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) hn1
  have hn3 := mul_ne_zero (mul_ne_zero hb hc) hn1
  have hn4 := mul_ne_zero hb hn1
  refine ⟨⟨⟨⟨hp7.1, H8⟩, H9, hp3.1⟩, ⟨hp8.1, H8⟩, H9, hp3.1⟩, ⟨⟨⟨⟨⟨⟨H7, hp2.1⟩, H9, hp3.1⟩,
      hn2⟩, hn3⟩, hn4⟩, fun _ => FunctionHasDerivativeAt.arctan ac H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H9)
  have hn5 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow x m = X4 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.heads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.heads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy with
  id := "integration.rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:97"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.conditions rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.body
        rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.result rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions, rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨rfl, hb, hc, hn1⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hd : d ≠ 0 := by
    intro h
    apply L.pow.ne_zero _ _ H8
    simp [h]
  have hp2 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q * (d + c ^ 2 * d * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H7 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := x) (e := m + -1 * 1) (r := P.pow x m * x⁻¹) 1 (-1) H7 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H7 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn2 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) hn1
  have hn3 := mul_ne_zero (mul_ne_zero hb hc) hn1
  have hn4 := mul_ne_zero hb hn1
  refine ⟨⟨⟨⟨hp7.1, H8⟩, H9, hp3.1⟩, ⟨hp8.1, H8⟩, H9, hp3.1⟩, ⟨⟨⟨⟨⟨⟨H7, hp2.1⟩, H9, hp3.1⟩,
      hn2⟩, hn3⟩, hn4⟩, fun _ => FunctionHasDerivativeAt.arctan ac H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H9)
  have hn5 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow x m = X4 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule105XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction with
  id := "integration.rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:98"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")), .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.conditions rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.body rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.result rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.integrals :=
        by
  refine L.reduction_holds (derivative% rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions, rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨rfl, hb, hn1⟩ := hc
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hc : c ≠ 0 := left_ne_zero_of_mul H9
  have hd : d ≠ 0 := by
    intro h
    apply L.pow.ne_zero _ _ H8
    simp [h]
  have hp2 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q * (d + c ^ 2 * d * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p * (a + b * I.arctan (c * x)⁻¹)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H7 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := x) (e := m + -1 * 1) (r := P.pow x m * x⁻¹) 1 (-1) H7 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H7 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn2 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) hn1
  have hn3 := mul_ne_zero (mul_ne_zero hb hc) hn1
  have hn4 := mul_ne_zero hb hn1
  refine ⟨⟨⟨⟨hp7.1, H8⟩, ⟨H9, H10⟩, hp3.1⟩, ⟨hp8.1, H8⟩, ⟨H9, H10⟩, hp3.1⟩, ⟨⟨⟨⟨⟨⟨H7, hp2.1⟩,
      ⟨H9, H10⟩, hp3.1⟩, hn2⟩, hn3⟩, hn4⟩, fun _ => FunctionHasDerivativeAt.arctan ac H10 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H10)
  have hn5 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow x m = X4 at *
  generalize eD1 : 1 + (c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide)))
    fun E _ => rubi05_03_04Rule106XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
