module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules009To046AndUnreleasedRules045To046
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting.conditions rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting.body rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting.result rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "m" = m, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x)) (e := (k1 : 𝕜)) (r := I.sin (d + e * x) ^ k1) k1
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.cos (f + g * x)) (e := (k2 : 𝕜)) (r := I.cos (f + g * x) ^ k2) k2
      (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨H6, hp1.1, hp2.1⟩, ?_⟩
  ring

theorem rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting.heads rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting.heads], fun E _ => rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting.heads rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting.heads], fun E _ => rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting.conditions rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting.body rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting.result rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "p" = p, env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d,
      env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k3 : 𝕜)) (r := x ^ k3) k3 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.sin (d + e * x)) (e := (k1 : 𝕜)) (r := I.sin (d + e * x) ^ k1) k1
      (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.cos (f + g * x)) (e := (k2 : 𝕜)) (r := I.cos (f + g * x) ^ k2) k2
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨hp1.1, H7⟩, hp2.1, hp3.1⟩, ?_⟩
  ring

theorem rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting.heads rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting.heads], fun E _ => rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting.heads rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting.heads], fun E _ => rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByParts.heads rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

theorem rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByParts.heads rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByParts .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule039XPowerTimesExpTimesSinPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

theorem rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByParts.heads rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

theorem rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByParts.heads rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByParts .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule040XPowerTimesExpTimesCosPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

theorem rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByParts.heads rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

theorem rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByParts.heads rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByParts .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07UnreleasedRule045XPowerTimesExpTimesSinPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

theorem rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByParts.heads rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

theorem rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByParts.heads rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByParts .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07UnreleasedRule046XPowerTimesExpTimesCosPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

end

end OSR.Rubi
