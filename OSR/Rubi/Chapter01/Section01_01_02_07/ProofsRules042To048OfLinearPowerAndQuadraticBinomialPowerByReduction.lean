module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules024To048
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨Hg1, -, H1, -, H2, H3, H4, H5, H6⟩ := hc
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
  have hn1 : n + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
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

theorem rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨Hg1, H1, -, -, H2, H3, H4, H5, H6⟩ := hc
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

theorem rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨Ho1, Hg1, -, Ho2, Ho3, H1, H2, H3, H4⟩ := hc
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
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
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

theorem rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨Ho1, Ho2, H1, H2, H3, H4⟩ := hc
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
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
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

theorem rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

/-- `rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction` where the denominators of the result are not zero. -/
def rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule := {rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction with
  id := rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "d") (.int 2))
      (.var "a")) (.app2 .mul (.pow (.var "c") (.int 2)) (.var "b"))) (.int 0)]}

/-- The heads `rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.heads : List HeadSemantics := rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction.heads

theorem rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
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
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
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

theorem rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.heads rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.heads, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.heads rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.heads, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

/-- `rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction` where the denominators of the result are not zero. -/
def rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule := {rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction with
  id := rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "d") (.int 2))
      (.var "a")) (.app2 .mul (.pow (.var "c") (.int 2)) (.var "b"))) (.int 0)]}

/-- The heads `rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.heads : List HeadSemantics := rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction.heads

theorem rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H1, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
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
  have hn1 : n + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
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

theorem rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.heads rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.heads, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.heads rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.heads, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
