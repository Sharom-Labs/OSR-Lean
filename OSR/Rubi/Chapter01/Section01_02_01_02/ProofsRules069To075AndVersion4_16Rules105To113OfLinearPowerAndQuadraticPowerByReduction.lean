module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction.result
        rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, Ho1, Ho2, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * c * (p + 1) ≠ 0 := by
    rw [show 2 * a * c * (p + 1) = 2 * a * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (hn1)
  have hn3 : (p + 1) * -2 * a * c ≠ 0 := by
    rw [show (p + 1) * -2 * a * c = (-2) * a * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (hn1)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule112LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

/-- `rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate : CalculusRule := {rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction with
  id := rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "a"))
      (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)]}

/-- The heads `rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate.heads : List HeadSemantics := rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction.heads

theorem rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate.conditions rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate.body
        rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate.result rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨Ho1, Ho2, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H4 (by linear_combination h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate.heads rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate.heads, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate.heads rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate.heads, rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule072LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

/-- `rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate : CalculusRule := {rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction with
  id := rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "e")
      (.int 2)) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))
      (.var "e"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")) (.app2 .mul (.int (-1)) (.pow
      (.var "b") (.int 2)))) (.int 0)]}

/-- The heads `rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate.heads : List HeadSemantics := rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction.heads

theorem rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate.conditions rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate.body
        rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate.result rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H5 (by linear_combination h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H6 (by linear_combination h)
  have hn3 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (-1)
        * (a * e ^ 2 - b * d * e + c * d ^ 2) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3)
  refine ⟨⟨H7, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn6 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn7 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  generalize eD3 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate.heads rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate.heads, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate.heads rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate.heads, rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule073LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨Hg1, -, H1, -, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H7⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule069LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨Hg1, H1, -, -, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H6, hp4.1⟩, ⟨⟨⟨hp1.1, H7⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (H2) (H1)⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule070LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- `rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate : CalculusRule := {rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction with
  id := rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "a"))
      (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)]}

/-- The heads `rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate.heads : List HeadSemantics := rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction.heads

theorem rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate.conditions rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate.body
        rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate.result rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨Ho1, Hg1, -, Ho2, Ho3, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H4 (by linear_combination h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H5, hp1.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate.heads rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate.heads, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate.heads rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate.heads, rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule071LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

/-- `rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate : CalculusRule := {rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction with
  id := rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "e")
      (.int 2)) (.var "a")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))
      (.var "e"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "c"))) (.int 0)]}

/-- The heads `rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate.heads : List HeadSemantics := rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction.heads

theorem rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate.conditions rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate.body
        rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate.result rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, -, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H7 (by linear_combination h)
  have hn3 : (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show (m + 1) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (m + 1) * (a * e ^ 2 - b * d
        * e + c * d ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨hp1.1, H9⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate.heads rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate.heads, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate.heads rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate.heads, rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule075LinearPowerTimesQuadraticPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction.result
        rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, H2, H3, Hg1, -, H4, -, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H4) (by linear_combination h)
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H10⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule105LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction.result
        rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, Hg1, -, H2, -, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + c * x ^ 2) (e := p + -1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 2) p
      * (a + c * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H4) (hn1)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H9⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : a + c * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule106LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction.result
        rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, H2, H3, Hg1, H4, -, -, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H9, hp4.1⟩, ⟨⟨⟨hp1.1, H10⟩, mul_ne_zero (H5) (H4)⟩, mul_ne_zero (H5) (H4)⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule107LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction.result
        rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, Hg1, H2, -, -, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + c * x ^ 2) (e := p + -1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 2) p
      * (a + c * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H8, hp4.1⟩, ⟨⟨⟨hp1.1, H9⟩, mul_ne_zero (H4) (H2)⟩, mul_ne_zero (H4) (H2)⟩, ?_⟩
  have hx1 : a + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : a + c * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule108LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction.result
        rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, H2, H3, Ho1, Hg1, -, Ho2, Ho3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H7, hp1.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule109LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction.result
        rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, Ho1, Hg1, -, Ho2, Ho3, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * (p + 1) ≠ 0 := by
    rw [show 2 * a * (p + 1) = 2 * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H6, hp1.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule110LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction.result
        rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, H2, H3, Ho1, Ho2, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule111LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction.result
        rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, H2, H3, Ho1, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : (p + 1) * (b ^ 2 + -1 * 4 * a * c) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show (p + 1) * (b ^ 2 + -1 * 4 * a * c) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (-1)
        * (a * e ^ 2 - b * d * e + c * d ^ 2) * (4 * a * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3)
  refine ⟨⟨H8, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hn5 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  generalize eD3 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule113LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

end

end OSR.Rubi
