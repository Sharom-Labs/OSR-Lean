module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules007To074AndVersion4_16Rules065To116
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LogAbs
import OSR.Toolkit.SquareRootRatio

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated.conditions rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated.body rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated.result rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, ⟨k1, rfl⟩, -, -, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  exact ⟨H7, H8⟩

theorem rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated.heads rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated.heads], fun E _ => rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated.heads rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated.heads], fun E _ => rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated.conditions rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated.body rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated.result rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c at *
  obtain ⟨H1, ⟨k1, rfl⟩, -, -, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  exact ⟨H6, H7⟩

theorem rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated.heads rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated.heads], fun E _ => rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated.heads rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated.heads], fun E _ => rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Rubi 4.17.3.0 1.2.1.2 #45, with b^2 - 4 a c ≥ 0. -/
def rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x"))) (.var "p"))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 201548
  description := "Rubi 4.17.3.0 1.2.1.2 #45"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#45"

/-- The heads `rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate.heads : List HeadSemantics := rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting.heads

theorem rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate.result rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, ⟨k2, rfl⟩, H1, H2, H3, H4, Hg1⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b * x + c
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H4)
      (by ring) (rfl)
  have hq_1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ^ 2 = (-1) * 4 * a * c + b ^ 2 := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)]; ring
  have hn1 : 4 * c * (a + b * x + c * x ^ 2) ≠ 0 := by
    rw [show 4 * c * (a + b * x + c * x ^ 2) = 4 * c * (a + b * x + c * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) ((L.pow.ne_zero _ _ H6))
  have hn2 : b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2
        * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hz1 : (2 : 𝕜) ^ (-k1) = ((2 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c
      * x) (e := (k1 : 𝕜)) (r := (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (b + 2 * c
          * x - I.root (b ^ 2 + -1 * 4 * a * c) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) by (generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X4 at *; field_simp; ring), mul_zpow, ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn4 : b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c
        * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  have hp5 := L.pow_eq_of_zpow_eq (v := b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c
      * x) (e := (k1 : 𝕜)) (r := (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹) k1 (hn5)
      (by ring) (by
      rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (b + 2 * c
          * x + I.root (b ^ 2 + -1 * 4 * a * c) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) by (generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X4 at *; field_simp; ring), mul_zpow, ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨hp1.1, (L.rootDefined_of_nonneg _ Hg1), hp4.1⟩, (L.rootDefined_of_nonneg _ Hg1), hp5.1⟩, ⟨hp3.1,
      (zpow_ne_zero k1 H4)⟩, ?_⟩
  have hq_2 : (4 * c) * (a + b * x + c * x ^ 2) = 1 * ((b + 2 * c * x - I.root (b ^ 2 + -1 * 4
      * a * c) 2) * (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2)) := by
    linear_combination 1 * hq_1
  have hn6 : 4 * c ≠ 0 := by
    rw [show 4 * c = 4 * c by ring]
    exact mul_ne_zero (by norm_num) (H4)
  have hz3 : (2 : 𝕜) ^ (2
      * k1) = ((2 : 𝕜) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (4 * c) ^ k1 = ((2 : 𝕜) ^ k1) ^ 2 * c ^ k1 := by
    rw [show 4 * c = (2 : 𝕜) ^ (2 : ℤ) * c by ring, mul_zpow, ← zpow_mul (2 : 𝕜),
        show (2 : ℤ) * k1 = 2 * k1 by ring, hz3]
  have hz2 : (a + b * x + c * x ^ 2) ^ k1 = (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a
      * c) 2) ^ k1 * (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1 * 1
      * (((2 : 𝕜) ^ k1) ^ 2 * c ^ k1)⁻¹ := by
    rw [zpow_eq_mul_zpow_div_of_factorization hq_2 hn6, hb1, one_zpow]
  rw [hz2]
  ring

theorem rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate.heads rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate.heads, rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting.heads],
      fun E _ => rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate.heads rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate.heads, rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewriting.heads],
      fun E _ => rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq1, H1, Ho1, H2, -, -, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H4 (by linear_combination -h)
  obtain rfl : b = (-1) * 2 * c * d / -e := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + (-1) * 2 * c * d / -e * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p * (a + (-1)
      * 2 * c * d / -e * x + c * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + (-1) * 2 * c * d / -e * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + (-1) * 2 * c * d / -e * x + c
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H9⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H5) (H2)⟩,
      mul_ne_zero (pow_ne_zero _ (H5)) (H2)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule020LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6⟩ := hc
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
  refine ⟨⟨hp5.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H5) (H1)⟩, mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Rule074LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction.result
        rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, hq1, H2, Ho1, H3, -, -, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H5 (by linear_combination -h)
  obtain rfl : b = (-1) * 2 * c * d / -e := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + (-1) * 2 * c * d / -e * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p * (a + (-1)
      * 2 * c * d / -e * x + c * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + (-1) * 2 * c * d / -e * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + (-1) * 2 * c * d / -e * x + c
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H10⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H6) (H3)⟩,
      mul_ne_zero (pow_ne_zero _ (H6)) (H3)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + (-1) * 2 * c * d / -e * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule065LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction.body rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction.result
        rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, H2, H3, -, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H8) (H4)⟩, mul_ne_zero (H8) (H4)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction.heads rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule115LinearPowerTimesQuadraticPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction.result
        rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + c * x ^ 2) (e := p + 1) (r := P.pow (a + c * x ^ 2) p * (a + c
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H10⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H7) (H2)⟩, mul_ne_zero (H7) (H2)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction.heads rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule116LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end


section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem hasDerivAt_scaled_trinomial_log {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {log : 𝕜 → 𝕜} {a b c d e k t : 𝕜} (hb : b ≠ 0) (hk : k ≠ 0)
    (h : 2 * c * d - b * e = 0)
    (hl : HasDerivAt log (k * (a + b * t + c * t ^ 2))⁻¹ (k * (a + b * t + c * t ^ 2))) :
    HasDerivAt (fun w => d * log (k * (a + b * w + c * w ^ 2)) * b⁻¹)
      ((d + e * t) * (a + b * t + c * t ^ 2)⁻¹) t := by
  have hx : HasDerivAt (fun w => k * (a + b * w + c * w ^ 2)) (k * (b + c * (2 * t))) t := by
    apply (((((hasDerivAt_id t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)).const_mul k).congr_deriv
    norm_num [id]
  have he : d * (b + c * (2 * t)) = b * (d + e * t) := by linear_combination t * h
  refine (((hl.comp t hx).const_mul d).mul_const b⁻¹).congr_deriv ?_
  rw [mul_inv]
  calc
    _ = (k⁻¹ * k) * (d * (b + c * (2 * t))) * b⁻¹ * (a + b * t + c * t ^ 2)⁻¹ := by ring
    _ = (d + e * t) * (a + b * t + c * t ^ 2)⁻¹ := by
      rw [he, inv_mul_cancel₀ hk, one_mul, mul_comm b (d + e * t), mul_assoc (d + e * t), mul_inv_cancel₀ hb, mul_one]

/-- Over the reals, write the logarithm of the absolute value. -/
def rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAbsoluteValueForm : CalculusRule := { rubi01_02_01_02Rule007LinearOverQuadraticClosedForm with
  id := "integration.rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.var "d") (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))) (.pow (.var "b") (.int (-1))))
  description := "Linear numerator over a quadratic trinomial, with the real logarithm of an absolute value" }

def rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = -4`, `b = c = d = k(a,b,c) = 1`, `e = 2`, near `x = 1`. -/
theorem rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAbsoluteValueForm.heads rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAbsoluteValueForm.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAbsoluteValueForm.conditions rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAbsoluteValueForm.body rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAbsoluteValueForm.result
  intro env hc t hF
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAbsoluteValueForm, rubi01_02_01_02Rule007LinearOverQuadraticClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, ln_defined_abs_real, ln_abs_real] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [a, b, c] = k at *
  obtain ⟨h, ⟨kd, k0⟩, -, -, b0, -⟩ := hc
  have h0 : ∀ᶠ w in 𝓝 t, a + b * w + c * w ^ 2 ≠ 0 := hF.mono fun w hw =>
    hw.elim id fun hd => (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hd
  refine ⟨⟨⟨⟨kd, .of_forall fun w => abs_defined_real E _⟩, k0, h0⟩, .inl b0⟩, ?_⟩
  exact hasDerivAt_scaled_trinomial_log (a := a) b0 k0 h
    (Real.hasDerivAt_log (mul_ne_zero k0 h0.self_of_nhds))

/-- Keep the complex result unchanged, removing only the principal logarithm's cut. -/
def rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_02_01_02Rule007LinearOverQuadraticClosedForm with
  id := "integration.rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts"
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))]
  description := "Linear numerator over a quadratic trinomial, off the principal logarithm's cut" }

def rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts.conditions rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts.body rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp only [rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts] at hc
  slope_values [rubi01_02_01_02Rule007LinearOverQuadraticClosedForm] at hc
  have hc0 : env "c" ≠ 0 := by tauto
  have hk : (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "a", env "b", env "c"] ≠ 0 := by tauto
  exact ⟨.of_forall fun w => by slope_values [rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts]; tauto,
    ((hasNonzeroDerivativeNear_of_quadratic (t := t) (a := env "a") (b := env "b") hc0 (fun _ => rfl)).const_mul hk).congr fun v => by
      simp [exprValue, evalWithPowers, evalArgumentsWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two]⟩

/-- Instance: `a = -4`, `b = c = d = k(a,b,c) = 1`, `e = 2`, near `x = I`. -/
theorem rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts.heads rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts.heads, AllHeadsHaveMeaning], fun E _ => ⟨rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts.body rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts.offCutComplex) rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts.result
  intro env hc t ht
  have hF := ht.mono fun w hw => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hw).1
  have hC := ht.mono fun w hw => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hw).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear ht
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi01_02_01_02Rule007LinearOverQuadraticClosedFormAwayFromBranchCuts, rubi01_02_01_02Rule007LinearOverQuadraticClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two] at hc hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [a, b, c] = k at *
  obtain ⟨h, ⟨kd, k0⟩, -, -, b0, -⟩ := hc
  have hs := hC.2.self_of_nhds
  refine ⟨⟨⟨kd, hC.2.mono fun w hw => show _ from Complex.slitPlane_ne_zero hw⟩, .inl b0⟩, ?_⟩
  simp only [show ∀ w, (FieldInterpretation.complex.withHeadInterpretation E).ln w = Complex.log w from fun _ => rfl]
  exact hasDerivAt_scaled_trinomial_log (a := a) b0 k0 h
    (Complex.hasDerivAt_log hs)

end

end OSR.Rubi
