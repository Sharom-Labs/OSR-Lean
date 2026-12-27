module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion.conditions rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion.body rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion.result rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2] at H11 H13 ⊢
  refine ⟨⟨⟨hp3.1, hp1.1, H11⟩, ⟨hp3.1, hp1.1, H11⟩, hp1.1, H13⟩, ⟨⟨hp2.1, H8⟩, hp2.1, H8⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion.heads rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion.heads], fun E _ => rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion.heads rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion.heads], fun E _ => rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion.conditions rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion.body rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion.result rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Hg2, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  simp only [hp1.2] at H7 H9 ⊢
  have hp2 := L.shift (v := a + b * x ^ k1) (e := p + -1 * 1) (r := P.pow (a + b * x ^ k1) p
      * (a + b * x ^ k1)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, ⟨hp1.1, hp2.1⟩, hp1.1, H9⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : a + b * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize x ^ k1 = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion.heads rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion.heads], fun E _ => rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion.heads rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion.heads], fun E _ => rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, Ho1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hb1 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp6 := L.shift (v := e * x) (e := m + (k1 : 𝕜)) (r := P.pow (e * x) m * (e ^ k1
      * x ^ k1)) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H11 H13 ⊢
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * x ^ k1) (e := q + 1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := c + d * x ^ k1) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ k1) q) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * c * e * (m + 1) ≠ 0 := by
    rw [show a * c * e * (m + 1) = a * c * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H6)) (H2)) (hn1)
  have hn3 : a * c * e ^ k1 * (m + 1) ≠ 0 := by
    rw [show a * c * e ^ k1 * (m + 1) = e ^ k1 * a * c * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H2)) (H3)) (H6)) (hn1)
  refine ⟨⟨⟨⟨hp6.1, hp1.1, H11⟩, hp1.1, H13⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hp1.1, hp8.1⟩,
      hn2⟩, hp3.1, hn3⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction.heads rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

end

end OSR.Rubi

/-! ### Corrected rules that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The first integral has (a + b x^n)^p for the list's (a + b x^n)^(p - 1). -/
def rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansionCorrected : CalculusRule where
  id := "integration.rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "n", "p", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 201235
  description := "RUBI 1.1.3.4 #48"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:48" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#48"

theorem rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansionCorrected_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansionCorrected.conditions rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansionCorrected.body
      rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansionCorrected.result rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansionCorrected.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansionCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨hx, hp⟩, hx', hD⟩ := hF
  have hq := L.shift 1 1 hp rfl (e := p + 1) (by push_cast; ring) rfl
  have hB := L.pow.ne_zero _ _ hp
  refine ⟨⟨⟨hx, hp⟩, ⟨hx, hq.1⟩, hx, hD⟩, ⟨hc, hc⟩, ?_⟩
  rw [hq.2, zpow_one, zpow_one]
  linear_combination (x * P.pow (a + b * P.pow x n) p) * ((c + d * P.pow x n)⁻¹ * mul_inv_cancel₀ hc -
    b * (b * c + -1 * a * d)⁻¹ * mul_inv_cancel₀ hD)

theorem rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansionCorrected_holds_real : rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansionCorrected.HoldsForAllExponents .real := rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansionCorrected_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansionCorrected_holds_complex : rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansionCorrected.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_04Rule045XTimesBinomialPowerOverBinomialExpansionCorrected_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
