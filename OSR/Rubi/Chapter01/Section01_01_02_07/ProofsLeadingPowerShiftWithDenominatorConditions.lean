module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRules042To048OfLinearPowerAndQuadraticBinomialPowerByReduction
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules027To047
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Recurrences with only denominator conditions

Integral shifts of defined powers suffice. The original exponent tests select a
recurrence but are not used to differentiate its result.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:51"
  conditions := [.ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads : List OSR.HeadSemantics := []

theorem rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H3, hn1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x ^ 2) p
      * (a + b * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : d * (n + 1) ≠ 0 := by
    rw [show d * (n + 1) = d * (n + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H8⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads], fun E _ =>
    rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads], fun E _ =>
    rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:52"
  conditions := [.ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads : List OSR.HeadSemantics := []

theorem rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H3, H1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x ^ 2) p
      * (a + b * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H7, hp4.1⟩, ⟨⟨⟨hp1.1, H8⟩, mul_ne_zero (H3) (H1)⟩, mul_ne_zero (H3) (H1)⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : n + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads], fun E _ =>
    rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads], fun E _ =>
    rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:56"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads : List OSR.HeadSemantics := []

theorem rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H6, H1⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + -1 * 1 + -1) (r := P.pow (c + d * x) n * ((c + d
      * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + -1 * 2) (r := P.pow (c + d * x) n * ((c + d
      * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H9⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H6) (H1)⟩, mul_ne_zero (H6) (H1)⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : n + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads], fun E _ =>
    rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads], fun E _ =>
    rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:57"
  conditions := [.ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.pow (.var "d") (.int 2)) (.var "a")) (.app2 .mul (.pow (.var "c") (.int 2)) (.var "b"))) (.int 0)] }

noncomputable def rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.heads : List OSR.HeadSemantics := []

theorem rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.conditions rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.body
        rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.result rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hn1, H8⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : a * d ^ 2 + b * c ^ 2 ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : (n + 1) * (b * c ^ 2 + a * d ^ 2) ≠ 0 := by
    rw [show (n + 1) * (b * c ^ 2 + a * d ^ 2) = (n + 1) * (a * d ^ 2 + b * c ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨hp1.1, H10⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : b * c ^ 2 + a * d ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : b * c ^ 2 + a * d ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.heads rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.heads], fun E _ =>
    rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.heads rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.heads], fun E _ =>
    rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
