module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules069To079WithPowersOfXAndQuadraticBinomialByReduction
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules080To090OfXPower
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Raising the inverse-tangent exponent against balanced monomial and quadratic weights -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction with
  id := "integration.rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:79"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.conditions rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.body rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.result rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions, rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨rfl, hq1, hb, hc, hn1⟩ := hc
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hd : d ≠ 0 := by
    intro h
    apply L.pow.ne_zero _ _ H9
    simp [h]
  have hp1 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q * (d + c ^ 2 * d * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2
      * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1) (r := P.pow (f * x) ((-1)
      * 2 * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) hn1
  have hn3 := mul_ne_zero (mul_ne_zero hb hc) hn1
  refine ⟨⟨⟨hp6.1, H9⟩, H10, hp2.1⟩, ⟨⟨⟨⟨⟨H8, hp1.1⟩, H10, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H10 rfl⟩, ?_⟩
  have hf : f ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H10)
  have hn5 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X4 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.heads rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.heads rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arctan _))
    fun E _ => rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy with
  id := "integration.rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:71"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.conditions rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.body
        rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.result rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions, rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨rfl, hq1, hb, hc, hn1⟩ := hc
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hd : d ≠ 0 := by
    intro h
    apply L.pow.ne_zero _ _ H9
    simp [h]
  have hp1 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q * (d + c ^ 2 * d * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2
      * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1) (r := P.pow (f * x) ((-1)
      * 2 * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) hn1
  have hn3 := mul_ne_zero (mul_ne_zero hb hc) hn1
  refine ⟨⟨⟨hp6.1, H9⟩, H10, hp2.1⟩, ⟨⟨⟨⟨⟨H8, hp1.1⟩, H10, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H10 rfl⟩, ?_⟩
  have hf : f ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H10)
  have hn5 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X4 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arctan _))
    fun E _ =>
      rubi05_03_04Rule079XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction with
  id := "integration.rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:72"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.conditions rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.body rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.result rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions, rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨rfl, hq1, hb, hn1⟩ := hc
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hc : c ≠ 0 := left_ne_zero_of_mul H10
  have hd : d ≠ 0 := by
    intro h
    apply L.pow.ne_zero _ _ H9
    simp [h]
  have hp1 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q * (d + c ^ 2 * d * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p * (a + b * I.arctan (c * x)⁻¹)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2
      * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1) (r := P.pow (f * x) ((-1)
      * 2 * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) hn1
  have hn3 := mul_ne_zero (mul_ne_zero hb hc) hn1
  refine ⟨⟨⟨hp6.1, H9⟩, ⟨H10, H11⟩, hp2.1⟩, ⟨⟨⟨⟨⟨H8, hp1.1⟩, ⟨H10, H11⟩, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H11 rfl⟩, ?_⟩
  have hf : f ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hx1 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H11)
  have hn5 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X4 at *
  generalize eD1 : 1 + (c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide)))
    fun E _ => rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
