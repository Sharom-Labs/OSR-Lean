module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules053To068WithPowersOfXAndQuadraticBinomial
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

def rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction with
  id := "integration.rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:51"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.conditions rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.body rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.result rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions, rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, hb, hc, hn1⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hd : d ≠ 0 := by
    intro h
    apply H9
    simp [h]
  have hp1 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn2 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) hn1
  refine ⟨⟨H7, hp1.1⟩, ⟨⟨⟨⟨H7, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctan ac H7 rfl⟩, ?_⟩
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H7)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction with
  id := "integration.rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:52"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")), .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.conditions rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.body rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.result rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions, rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, hb, hn1⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hc : c ≠ 0 := left_ne_zero_of_mul H7
  have hd : d ≠ 0 := by
    intro h
    apply H10
    simp [h]
  have hp1 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p * (a + b * I.arctan (c * x)⁻¹)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn2 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) hn1
  refine ⟨⟨⟨H7, H8⟩, hp1.1⟩, ⟨⟨⟨⟨⟨H7, H8⟩, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctan ac H8 rfl⟩,
      ?_⟩
  have hn3 : x ≠ 0 := fun h => H7 (by linear_combination c * h)
  have hx1 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H8)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + (c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide)))
    fun E _ => rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction with
  id := "integration.rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:63"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.conditions rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.body rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.result rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions, rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨rfl, hb, hc, hn1⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hd : d ≠ 0 := by
    intro h
    apply H10
    simp [h]
  have hp1 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * (f * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) hn1
  refine ⟨⟨hp4.1, H8, hp1.1⟩, ⟨⟨⟨⟨H7, H8, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctan ac H8 rfl⟩,
      ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H8)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy with
  id := "integration.rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:55"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions.conditions rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions.body
        rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions.result rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions, rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨rfl, hb, hc, hn1⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hd : d ≠ 0 := by
    intro h
    apply H10
    simp [h]
  have hp1 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * (f * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) hn1
  refine ⟨⟨hp4.1, H8, hp1.1⟩, ⟨⟨⟨⟨H7, H8, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctan ac H8 rfl⟩,
      ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H8)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopyWithDenominatorConditions_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction with
  id := "integration.rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:56"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")), .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.conditions rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.body rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.result rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions, rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨rfl, hb, hn1⟩ := hc
  obtain ⟨⟨H7, ⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hc : c ≠ 0 := left_ne_zero_of_mul H8
  have hd : d ≠ 0 := by
    intro h
    apply H11
    simp [h]
  have hp1 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p * (a + b * I.arctan (c * x)⁻¹)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * (f * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd) hn1
  refine ⟨⟨hp4.1, ⟨H8, H9⟩, hp1.1⟩, ⟨⟨⟨⟨H7, ⟨H8, H9⟩, hp1.1⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H9 rfl⟩, ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  have hx1 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H9)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + (c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide)))
    fun E _ => rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
