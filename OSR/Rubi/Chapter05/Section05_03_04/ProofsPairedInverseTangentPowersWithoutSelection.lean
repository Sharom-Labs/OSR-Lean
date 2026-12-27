module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules121To161WithLogarithmsAndGeneralForms
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexArctanDerivative
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Recurrences for paired powers of inverse tangents -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction with
  id := "integration.rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:126"
  offCutComplex := []
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "b") (.int 0), .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

def rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.conditions rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.body rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.result rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.integrals :=
        by
  refine L.reduction_holds (derivative% rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions, rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "q" = q, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨rfl, H1, hn3⟩ := hc
  obtain ⟨⟨⟨⟨H6, H7⟩, H8⟩, H9, H10⟩, H11⟩ := hF
  have H2 : c ≠ 0 := left_ne_zero_of_mul H6
  have H4 : d ≠ 0 := by
    intro h
    exact H11 (by simp [h])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := q + 1)
    (r := P.pow (a + b * I.arctan (c * x)⁻¹) q * (a + b * I.arctan (c * x)⁻¹)) 1 1 H8 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := q + 1 + -1)
    (r := P.pow (a + b * I.arctan (c * x)⁻¹) q) 1 0 H8 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.arctan (c * x)) (e := p + -1)
    (r := P.pow (a + b * I.arctan (c * x)) p * (a + b * I.arctan (c * x))⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.arctan (c * x)) (e := p + -1 * 1)
    (r := P.pow (a + b * I.arctan (c * x)) p * (a + b * I.arctan (c * x))⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  have hn4 := mul_ne_zero (mul_ne_zero (mul_ne_zero H1 H2) H4) hn3
  have hn5 : q + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨⟨H6, H7⟩, hp3.1⟩, H9, hp6.1⟩, H11⟩, ⟨⟨⟨⟨⟨⟨H6, H7⟩, hp3.1⟩, H9, H10⟩, hn4⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H7 rfl, fun _ => FunctionHasDerivativeAt.arctan ac H9 rfl⟩, ?_⟩
  have hn6 : x ≠ 0 := fun h => H6 (by linear_combination c * h)
  have hx1 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H7)
  have hn7 : a + I.arctan (c * x) * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hx2 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H9)
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize I.arctan (c * x) = X2 at *
  generalize P.pow (a + b * X1) q = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : 1 + (c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : a + X2 * b = D2 at *
  generalize eD3 : 1 + (c * x) ^ 2 = D3 at *
  generalize eD4 : q + 1 = D4 at *
  generalize eD5 : d + c ^ 2 * d * x ^ 2 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions.heads],
    fun E _ => rubi05_03_04Rule138PowerOfLinearInArccotTimesPowerOfLinearInArctanOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (.complexWithHeads E) (ArctanDerivativeLaws.complex_with_heads E)⟩

def rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction with
  id := "integration.rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:127"
  offCutComplex := []
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "b") (.int 0), .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

def rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.conditions rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.body rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.result rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.integrals :=
        by
  refine L.reduction_holds (derivative% rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions, rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "q" = q, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨rfl, H1, hn3⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, ⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have H2 : c ≠ 0 := left_ne_zero_of_mul H8
  have H4 : d ≠ 0 := by
    intro h
    exact H11 (by simp [h])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)) (e := q + 1)
    (r := P.pow (a + b * I.arctan (c * x)) q * (a + b * I.arctan (c * x))) 1 1 H7 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.arctan (c * x)) (e := q + 1 + -1)
    (r := P.pow (a + b * I.arctan (c * x)) q) 1 0 H7 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + -1)
    (r := P.pow (a + b * I.arctan (c * x)⁻¹) p * (a + b * I.arctan (c * x)⁻¹)⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + -1 * 1)
    (r := P.pow (a + b * I.arctan (c * x)⁻¹) p * (a + b * I.arctan (c * x)⁻¹)⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  have hn4 := mul_ne_zero (mul_ne_zero (mul_ne_zero H1 H2) H4) hn3
  have hn5 : q + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨H6, hp3.1⟩, ⟨H8, H9⟩, hp6.1⟩, H11⟩, ⟨⟨⟨⟨⟨H6, hp3.1⟩, ⟨H8, H9⟩, H10⟩, hn4⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H6 rfl, fun _ => FunctionHasDerivativeAt.arctan ac H9 rfl⟩, ?_⟩
  have hn6 : x ≠ 0 := fun h => H8 (by linear_combination c * h)
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H6)
  have hn7 : a + I.arctan (c * x)⁻¹ * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hx2 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H9)
  generalize I.arctan (c * x) = X1 at *
  generalize I.arctan (c * x)⁻¹ = X2 at *
  generalize P.pow (a + b * X1) q = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : a + X2 * b = D2 at *
  generalize eD3 : 1 + (c * x)⁻¹ ^ 2 = D3 at *
  generalize eD4 : q + 1 = D4 at *
  generalize eD5 : d + c ^ 2 * d * x ^ 2 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions.heads],
    fun E _ => rubi05_03_04Rule139PowerOfLinearInArctanTimesPowerOfLinearInArccotOverQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (.complexWithHeads E) (ArctanDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
