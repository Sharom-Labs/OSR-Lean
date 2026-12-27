module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules037To044AndUnreleasedRules043To044
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting.conditions rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting.body rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting.result rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "m" = m, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (d + e * x)) (e := (k1 : 𝕜)) (r := I.fn .sinh (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .cosh (f + g * x)) (e := (k2 : 𝕜)) (r := I.fn .cosh (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H6, ⟨L.sinh_defined _, hp1.1⟩, L.cosh_defined _, hp2.1⟩, ?_⟩
  ring

theorem rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting.heads rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting.heads], fun E _ => rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting.heads rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting.heads], fun E _ => rubi06_07_07Rule043ExpTimesSinhPowerTimesCoshPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting.conditions rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting.body rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting.result rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "p" = p, env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d,
      env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k3 : 𝕜)) (r := x ^ k3) k3 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (d + e * x)) (e := (k1 : 𝕜)) (r := I.fn .sinh (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := I.fn .cosh (f + g * x)) (e := (k2 : 𝕜)) (r := I.fn .cosh (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hp1.1, H7⟩, ⟨L.sinh_defined _, hp2.1⟩, L.cosh_defined _, hp3.1⟩, ?_⟩
  ring

theorem rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting.heads rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting.heads], fun E _ => rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting.heads rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting.heads], fun E _ => rubi06_07_07Rule044XPowerTimesExpTimesSinhPowerTimesCoshPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByParts.heads rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

theorem rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByParts.heads rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByParts .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule037XPowerTimesExpTimesSinhPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

theorem rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByParts.heads rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

theorem rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByParts.heads rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByParts .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule038XPowerTimesExpTimesCoshPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).2⟩

theorem rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByParts.heads rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

theorem rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByParts.heads rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByParts .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07UnreleasedRule043XPowerTimesExpTimesSinhPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

theorem rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByParts.heads rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.realWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

theorem rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByParts.heads rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByParts .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07UnreleasedRule044XPowerTimesExpTimesCoshPowerByParts.heads], fun E _ =>
    shared_integral_reduction_holds_by_parts (PowerDerivativeLaws.complexWithHeads E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_evalWithPowers_f_mul_x fun env Φ v => (evalWithPowers_neg_mul_last_integral "f" (by decide) env Φ v).1⟩

end

end OSR.Rubi
