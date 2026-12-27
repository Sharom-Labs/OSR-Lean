module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRules042To048OfLinearPowerAndQuadraticBinomialPowerByReduction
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

def rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:53"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads : List OSR.HeadSemantics := []

theorem rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H3, hn1⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : 2 * a * (p + 1) ≠ 0 := by
    rw [show 2 * a * (p + 1) = 2 * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H5, hp1.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads], fun E _ =>
    rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads], fun E _ =>
    rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:54"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads : List OSR.HeadSemantics := []

theorem rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H3, H4, hn1⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + -1 * 1 + -1) (r := P.pow (c + d * x) n * ((c + d
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + -1 * 2) (r := P.pow (c + d * x) n * ((c + d
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : 2 * a * b * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * (p + 1) = 2 * a * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (hn1)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads], fun E _ =>
    rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads], fun E _ =>
    rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:55"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.pow (.var "d") (.int 2)) (.var "a")) (.app2 .mul (.pow (.var "c") (.int 2)) (.var "b"))) (.int 0)] }

noncomputable def rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.heads : List OSR.HeadSemantics := []

theorem rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.conditions rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.body
        rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.result rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H4, hn2, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : a * d ^ 2 + b * c ^ 2 ≠ 0 := fun h => H6 (by linear_combination h)
  have hn3 : 2 * a * (p + 1) * (b * c ^ 2 + a * d ^ 2) ≠ 0 := by
    rw [show 2 * a * (p + 1) * (b * c ^ 2 + a * d ^ 2) = 2 * (a * d ^ 2 + b * c ^ 2) * a
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)) (hn2)
  refine ⟨⟨H7, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : b * c ^ 2 + a * d ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : b * c ^ 2 + a * d ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.heads rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.heads], fun E _ =>
    rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.heads rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions.heads], fun E _ =>
    rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
