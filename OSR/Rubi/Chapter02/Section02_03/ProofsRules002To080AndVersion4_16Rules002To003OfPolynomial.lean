module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules002To107AndUnreleasedRule094AndVersion4_16Rules002To003
public import OSR.Toolkit.ExponentialRoot
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.GeneralRoot
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RealRule
import OSR.Toolkit.RootLeaves
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi02_03Rule002PolynomialTimesExpUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule002PolynomialTimesExpUnevaluated.heads rubi02_03Rule002PolynomialTimesExpUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule002PolynomialTimesExpUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi02_03Rule002PolynomialTimesExpUnevaluated_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule002PolynomialTimesExpUnevaluated.heads rubi02_03Rule002PolynomialTimesExpUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule002PolynomialTimesExpUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated.heads rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated.heads rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule005PolynomialTimesLinearPowerTimesExpUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated.heads rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated.heads rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule034PolynomialTimesExpOfBinomialInLinearUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated.heads rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated.heads rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule002PolynomialTimesExpUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi02_03Rule013ExpOfBinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi02_03Rule013ExpOfBinomialInLinearSubstitution.x rubi02_03Rule013ExpOfBinomialInLinearSubstitution.conditions rubi02_03Rule013ExpOfBinomialInLinearSubstitution.body rubi02_03Rule013ExpOfBinomialInLinearSubstitution.result
      rubi02_03Rule013ExpOfBinomialInLinearSubstitution.integrals rubi02_03Rule013ExpOfBinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"c", "d", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  exists_rat_eq_of_two_div_integer K (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.var rfl) (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.base_pow_of_root_substitution K r))) (by decide))

theorem rubi02_03Rule013ExpOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule013ExpOfBinomialInLinearSubstitution.heads rubi02_03Rule013ExpOfBinomialInLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule013ExpOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE => rubi02_03Rule013ExpOfBinomialInLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi02_03Rule013ExpOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

theorem rubi02_03Rule013ExpOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule013ExpOfBinomialInLinearSubstitution.heads rubi02_03Rule013ExpOfBinomialInLinearSubstitution .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule013ExpOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE => rubi02_03Rule013ExpOfBinomialInLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi02_03Rule013ExpOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_03Rule003PolynomialTimesExpRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule003PolynomialTimesExpRewriting.conditions rubi02_03Rule003PolynomialTimesExpRewriting.body rubi02_03Rule003PolynomialTimesExpRewriting.result rubi02_03Rule003PolynomialTimesExpRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule003PolynomialTimesExpRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "v0" = v0, env "v1" = v1 at *
  obtain ⟨-, H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  refine ⟨⟨H4, H3⟩, ?_⟩
  ring

theorem rubi02_03Rule003PolynomialTimesExpRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule003PolynomialTimesExpRewriting.heads rubi02_03Rule003PolynomialTimesExpRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule003PolynomialTimesExpRewriting.heads, Heads.isPolynomial], fun E _ => rubi02_03Rule003PolynomialTimesExpRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi02_03Rule003PolynomialTimesExpRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule003PolynomialTimesExpRewriting.heads rubi02_03Rule003PolynomialTimesExpRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule003PolynomialTimesExpRewriting.heads, Heads.isPolynomial], fun E _ => rubi02_03Rule003PolynomialTimesExpRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting.conditions rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting.body rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting.result rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "v0" = v0, env "v1" = v1 at *
  obtain ⟨-, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  refine ⟨⟨H7, H5, H6⟩, ?_⟩
  ring

theorem rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting.heads rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting.heads, Heads.isPolynomial], fun E _ => rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting.heads rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting.heads, Heads.isPolynomial], fun E _ => rubi02_03Rule006PolynomialTimesLinearPowerTimesExpRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi02_03Version4_16Rule003PolynomialTimesExpRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Version4_16Rule003PolynomialTimesExpRewriting.conditions rubi02_03Version4_16Rule003PolynomialTimesExpRewriting.body rubi02_03Version4_16Rule003PolynomialTimesExpRewriting.result rubi02_03Version4_16Rule003PolynomialTimesExpRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Version4_16Rule003PolynomialTimesExpRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "v0" = v0, env "v1" = v1 at *
  obtain ⟨-, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨H5, H4⟩, ?_⟩
  ring

theorem rubi02_03Version4_16Rule003PolynomialTimesExpRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Version4_16Rule003PolynomialTimesExpRewriting.heads rubi02_03Version4_16Rule003PolynomialTimesExpRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule003PolynomialTimesExpRewriting.heads, Heads.isPolynomial], fun E _ => rubi02_03Version4_16Rule003PolynomialTimesExpRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi02_03Version4_16Rule003PolynomialTimesExpRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Version4_16Rule003PolynomialTimesExpRewriting.heads rubi02_03Version4_16Rule003PolynomialTimesExpRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Version4_16Rule003PolynomialTimesExpRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi02_03Version4_16Rule003PolynomialTimesExpRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting.conditions rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting.body rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting.result rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨-, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  refine ⟨⟨⟨H6, H7⟩, H5⟩, ?_⟩
  ring

theorem rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting.heads rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting.heads, Heads.isPolynomial], fun E _ => rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting.heads rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting.heads, Heads.isPolynomial], fun E _ => rubi02_03Rule033PolynomialTimesExpOfBinomialInLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting.conditions rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting.body rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting.result rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "F" = F, env "g" = g, env "d" = d, env "e" = e, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨-, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.ext.fn "u" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "u" [x] ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨H10, H11⟩, ⟨H8, hp1.1⟩, H12⟩, ?_⟩
  ring

theorem rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting.heads rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting.heads, Heads.isPolynomial], fun E _ => rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting.heads rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting.heads, Heads.isPolynomial], fun E _ => rubi02_03Rule079PolynomialPowerTimesExpOfLinearPowerOverQuadraticRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting.conditions rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting.body rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting.result rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "F" = F, env "g" = g, env "d" = d, env "e" = e, env "n" = n,
      env "a" = a, env "c" = c at *
  obtain ⟨-, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.ext.fn "u" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "u" [x] ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨H10, H11⟩, ⟨H8, hp1.1⟩, H12⟩, ?_⟩
  ring

theorem rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting.heads rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting.heads rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi02_03Rule080PolynomialPowerTimesExpOfLinearPowerOverQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

/-! The substitution `y = F ^ (e (c + d x) / k)` -/

section

open OSR OSR.Calculus OSR.FractionalPower

/-- The quotient of the two rates in 2.3 #98. -/
abbrev Section02_03.logarithmRatioOfTwoExponentials : Expr := (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.app2 .mul (.app2 .mul (.var "s") (.var "t")) (.app1 .ln (.var "H")))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))

/-- The substitution `y = F ^ (e (c + d x) / k)`. -/
theorem rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {S : 𝕜 → Prop} (X : ConstantBasePowerLaws I P S) (D : DenominatorHeadHasItsMeaning I)
    (N : I.ext.GivesMeaning ⟨"rubi1", "Numerator"⟩ (Heads.unaryRationalHeadMeaning fun q => q.num)) :
    SubstitutionHoldsForAllExponents I P rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution.x rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution.conditions rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution.body rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution.result
      rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution.integrals rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_constant_factor_near (x := "x") (by decide) fun env hc => ?_
  have c₀ := hc (.rat Section02_03.logarithmRatioOfTwoExponentials) (List.mem_of_getElem? (i := 0) rfl)
  obtain ⟨q, hq⟩ := c₀.2
  have hh : env "h" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hg : env "g" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have ht : env "t" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hs : env "s" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
  have he : env "e" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl))
  have hd : env "d" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 8) rfl))
  have hL : env "d" * env "e" * I.ln (env "F") ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one (by
    have := c₀.1.2.2.2
    simpa [Expr.closed, evalWithPowers] using this)
  have hlF : I.ln (env "F") ≠ 0 := right_ne_zero_of_mul hL
  have hq' : env "g" * env "h" * I.ln (env "G") + env "s" * env "t" * I.ln (env "H") =
      q * (env "d" * env "e" * I.ln (env "F")) := by
    simp only [Section02_03.logarithmRatioOfTwoExponentials, evalWithPowers_mul, evalWithPowers_add, evalWithPowers_inv K, evalWithPowers_var] at hq
    change (env "g" * env "h" * I.ln (env "G") + env "s" * env "t" * I.ln (env "H")) *
      (env "d" * env "e" * I.ln (env "F"))⁻¹ = q at hq
    rw [← hq, inv_mul_cancel_right₀ hL]
  have hr : ∀ E : String → 𝕜, (∀ n, n ≠ "x" → n ≠ "I1" → E n = env n) →
      DefinedWithPowers I P E Section02_03.logarithmRatioOfTwoExponentials ∧ evalWithPowers I P E Section02_03.logarithmRatioOfTwoExponentials = q := fun E hE => by
    have c : ∀ n, n ≠ "x" → n ≠ "I1" → EqualValues I P env E (.var n) (.var n) := fun n h₁ h₂ =>
      .var (hE n h₁ h₂)
    obtain ⟨d, e⟩ := EqualValues.app2 .mul (.app2 .add
      (.app2 .mul (.app2 .mul (c "g" (by decide) (by decide)) (c "h" (by decide) (by decide)))
        (.app1 .ln (c "G" (by decide) (by decide))))
      (.app2 .mul (.app2 .mul (c "s" (by decide) (by decide)) (c "t" (by decide) (by decide)))
        (.app1 .ln (c "H" (by decide) (by decide)))))
      (.pow (.app2 .mul (.app2 .mul (c "d" (by decide) (by decide)) (c "e" (by decide) (by decide)))
        (.app1 .ln (c "F" (by decide) (by decide)))) (.int (-1)) fun h => h) c₀.1
    exact ⟨d, e.trans hq⟩
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  refine ⟨q.den * P.pow (env "G") (env "f" * env "h" + -env "c" * env "g" * env "h" * (env "d")⁻¹) *
    P.pow (env "H") (env "r" * env "t" + -env "c" * env "s" * env "t" * (env "d")⁻¹) *
    (env "d" * env "e" * I.ln (env "F"))⁻¹,
    fun v => P.pow (env "F") (env "e" * (env "c" + env "d" * v) * (q.den : 𝕜)⁻¹), fun v hF => ?_⟩
  have uv : ∀ w n, n ≠ "x" → evalWithPowers I P (Function.update env "x" w) (.var n) = env n := fun w n hn =>
    Function.update_of_ne hn _ _
  have ux : ∀ w, evalWithPowers I P (Function.update env "x" w) (.var "x") = w := fun w =>
    Function.update_self _ _ _
  have hG : S (env "G") := X.near _ (env "h" * env "f") (env "h" * env "g") v (mul_ne_zero hh hg)
    (hF.mono fun w hw => by
      have := hw.1.1.2.2.resolve_left (by simp [Expr.closed])
      simp only [evalWithPowers_mul, evalWithPowers_add, uv w _ (show "h" ≠ "x" by decide), uv w _ (show "G" ≠ "x" by decide), uv w _ (show "f" ≠ "x" by decide), uv w _ (show "g" ≠ "x" by decide), ux] at this
      rwa [mul_add, ← mul_assoc] at this)
  have hH : S (env "H") := X.near _ (env "t" * env "r") (env "t" * env "s") v (mul_ne_zero ht hs)
    (hF.mono fun w hw => by
      have := hw.1.2.2.2.resolve_left (by simp [Expr.closed])
      simp only [evalWithPowers_mul, evalWithPowers_add, uv w _ (show "H" ≠ "x" by decide), uv w _ (show "t" ≠ "x" by decide), uv w _ (show "r" ≠ "x" by decide), uv w _ (show "s" ≠ "x" by decide), ux] at this
      rwa [mul_add, ← mul_assoc] at this)
  have hS : S (env "F") := X.near _ (env "e" * env "c") (env "e" * env "d") v (mul_ne_zero he hd)
    (hF.mono fun w hw => by
      have := hw.2.1.2.2.2.2.resolve_left (by simp [Expr.closed])
      simp only [evalWithPowers_mul, evalWithPowers_add, uv w _ (show "F" ≠ "x" by decide), uv w _ (show "e" ≠ "x" by decide), uv w _ (show "c" ≠ "x" by decide), uv w _ (show "d" ≠ "x" by decide), ux] at this
      rwa [mul_add, ← mul_assoc] at this)
  have hv := hF.self_of_nhds
  have hdi := mul_inv_cancel₀ hd
  obtain ⟨m₁, m₂⟩ := X.exp_mul_exp_eq_mul_exp_div_den_zpow (q := q) (a₁ := env "h" * (env "f" + env "g" * v) * I.ln (env "G"))
    (a₂ := env "t" * (env "r" + env "s" * v) * I.ln (env "H"))
    (c₁ := (env "f" * env "h" + -env "c" * env "g" * env "h" * (env "d")⁻¹) * I.ln (env "G"))
    (c₂ := (env "r" * env "t" + -env "c" * env "s" * env "t" * (env "d")⁻¹) * I.ln (env "H"))
    (b := env "e" * (env "c" + env "d" * v) * I.ln (env "F")) (by
      linear_combination (v + env "c" * (env "d")⁻¹) * hq' +
        q * env "e" * env "c" * I.ln (env "F") * hdi)
  have hy : ∀ w, P.pow (env "F") (env "e" * (env "c" + env "d" * w) * (q.den : 𝕜)⁻¹) =
      I.exp (env "e" * (env "c" + env "d" * w) * I.ln (env "F") * (q.den : 𝕜)⁻¹) := fun w => by
    rw [X.exp_ln _ _ hS]
    congr 1
    ring
  have hy₀ := X.exp_ne_zero (env "e" * (env "c" + env "d" * v) * I.ln (env "F") * (q.den : 𝕜)⁻¹)
  have hden : ∀ E : String → 𝕜, (∀ n, n ≠ "x" → n ≠ "I1" → E n = env n) →
      DefinedWithPowers I P E (denominatorHeadExpression Section02_03.logarithmRatioOfTwoExponentials) ∧ evalWithPowers I P E (denominatorHeadExpression Section02_03.logarithmRatioOfTwoExponentials) = q.den := fun E hE =>
    D.denominator_eval (hr E hE).1 (hr E hE).2
  have hu : ∀ w, ∀ n, n ≠ "x" → n ≠ "I1" → Function.update env "x" w n = env n := fun w n hn _ =>
    Function.update_of_ne hn _ _
  have hB := hu (P.pow (env "F") (env "e" * (env "c" + env "d" * v) * (q.den : 𝕜)⁻¹))
  have hx : evalWithPowers I P (Function.update env "x"
      (P.pow (env "F") (env "e" * (env "c" + env "d" * v) * (q.den : 𝕜)⁻¹))) (.var "x") = _ := ux _
  have hF' : P.pow (env "F") (env "e" * (env "c" + env "d" * v)) =
      I.exp (env "e" * (env "c" + env "d" * v) * I.ln (env "F")) := X.exp_ln _ _ hS
  rw [hy v] at hB hx
  -- the power `(a + b y ^ k) ^ p`
  obtain ⟨d₁, e₁⟩ := hden _ hB
  obtain ⟨d₂, e₂⟩ := K.evalWithPowers_pow_of_int_exponent (b := .var "x") (z := q.den) trivial hx hy₀ d₁ (by rw [e₁]; simp)
  obtain ⟨d₃, e₃⟩ := K.evalWithPowers_pow_of_int_exponent (b := .var "x") (z := q.num - 1)
    (e := .app2 .add (.head ⟨"rubi1", "Numerator"⟩ (.args [Section02_03.logarithmRatioOfTwoExponentials])) (.app2 .mul (.int (-1)) (.int 1)))
    trivial hx hy₀ (by
      obtain ⟨h₁, h₂⟩ := N [(q : 𝕜)]
      refine ⟨⟨⟨(hr _ hB).1, trivial⟩, ?_⟩, trivial, trivial⟩
      change I.ext.headDefined _ [evalWithPowers I P _ Section02_03.logarithmRatioOfTwoExponentials]
      rw [(hr _ hB).2]
      exact h₂.2 ⟨q, rfl⟩) (by
      obtain ⟨h₁, h₂⟩ := N [(q : 𝕜)]
      have : evalWithPowers I P (Function.update env "x" (I.exp (env "e" * (env "c" + env "d" * v) *
          I.ln (env "F") * (q.den : 𝕜)⁻¹))) (.head ⟨"rubi1", "Numerator"⟩ (.args [Section02_03.logarithmRatioOfTwoExponentials])) = q.num := by
        change I.ext.head _ [evalWithPowers I P _ Section02_03.logarithmRatioOfTwoExponentials] = _
        rw [(hr _ hB).2, h₁]
        simp [Heads.ratValue?_cast]
      simp only [evalWithPowers_add, evalWithPowers_mul, evalWithPowers_int, this]
      push_cast
      ring)
  rw [zpow_natCast, m₂] at e₂
  have ha : EqualValues I P (Function.update env "x" v) (Function.update env "x" (I.exp (env "e" *
      (env "c" + env "d" * v) * I.ln (env "F") * (q.den : 𝕜)⁻¹)))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e")
        (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (denominatorHeadExpression Section02_03.logarithmRatioOfTwoExponentials)))) (.var "p")) :=
    .pow (.app2 .add (.var ((hB "a" (by decide) (by decide)).trans (hu v "a" (by decide) (by decide)).symm))
      (.app2 .mul (.var ((hB "b" (by decide) (by decide)).trans (hu v "b" (by decide) (by decide)).symm))
      fun _ => ⟨d₂, e₂.trans (by
        change _ = P.pow _ _
        simp only [evalWithPowers_mul, evalWithPowers_add, ux, uv v _ (show "F" ≠ "x" by decide), uv v _ (show "e" ≠ "x" by decide), uv v _ (show "c" ≠ "x" by decide), uv v _ (show "d" ≠ "x" by decide), hF'])⟩))
      (.var ((hB "p" (by decide) (by decide)).trans (hu v "p" (by decide) (by decide)).symm))
      (by decide)
  obtain ⟨d₄, e₄⟩ := ha hv.2
  have hD : HasStrictDerivAt (fun w => P.pow (env "F") (env "e" * (env "c" + env "d" * w) * (q.den : 𝕜)⁻¹))
      (I.exp (env "e" * (env "c" + env "d" * v) * I.ln (env "F") * (q.den : 𝕜)⁻¹) *
        (env "e" * env "d" * I.ln (env "F") * (q.den : 𝕜)⁻¹)) v := by
    simp only [hy]
    exact (X.deriv _).comp v (((((((hasStrictDerivAt_id v).const_mul (env "d")).const_add (env "c")).const_mul
      (env "e")).mul_const (I.ln (env "F"))).mul_const ((q.den : 𝕜)⁻¹)).congr_deriv (by ring))
  refine ⟨?_, fun E hE _ => ?_, ?_, _, hD, mul_ne_zero hy₀ (mul_ne_zero (mul_ne_zero
    (mul_ne_zero he hd) hlF) (inv_ne_zero hk)), ?_⟩
  · obtain ⟨d₁, e₁⟩ := hden _ (hu v)
    have e₂ : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.app2 .mul (.var "e")
        (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (denominatorHeadExpression Section02_03.logarithmRatioOfTwoExponentials) (.int (-1)))) =
        env "e" * (env "c" + env "d" * v) * (q.den : 𝕜)⁻¹ := by
      simp only [evalWithPowers_mul, evalWithPowers_add, evalWithPowers_inv K, e₁, ux, uv v _ (show "e" ≠ "x" by decide), uv v _ (show "c" ≠ "x" by decide), uv v _ (show "d" ≠ "x" by decide)]
    refine ⟨⟨trivial, ⟨⟨trivial, trivial, trivial, trivial⟩, definedWithPowers_inv _ d₁ (e₁.trans_ne hk)⟩,
      .inr (X.defined _ _ ?_)⟩, ?_⟩
    · rwa [uv v _ (by decide)]
    · change P.pow _ (evalWithPowers I P (Function.update env "x" v) _) = _
      rw [e₂, uv v _ (by decide)]
  · obtain ⟨d₁, e₁⟩ := hden E hE
    have ev : ∀ n, n ≠ "x" → n ≠ "I1" → evalWithPowers I P E (.var n) = env n := hE
    have ed : evalWithPowers I P E (.var "d") ≠ 0 := by rwa [ev _ (by decide) (by decide)]
    have dL : DefinedWithPowers I P E (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) :=
      (hr E hE).1.2.1
    have eL : evalWithPowers I P E (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) =
        env "d" * env "e" * I.ln (env "F") := by
      change evalWithPowers I P E (.var "d") * evalWithPowers I P E (.var "e") * I.ln (evalWithPowers I P E (.var "F")) = _
      simp only [ev _ (show "d" ≠ "x" by decide) (by decide), ev _ (show "e" ≠ "x" by decide)
        (by decide), ev _ (show "F" ≠ "x" by decide) (by decide)]
    refine ⟨⟨⟨⟨d₁, trivial, ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩,
      definedWithPowers_inv _ trivial ed⟩, .inr (X.defined _ _ ?_)⟩, trivial, ⟨⟨trivial, trivial⟩,
      ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, definedWithPowers_inv _ trivial ed⟩,
      .inr (X.defined _ _ ?_)⟩, definedWithPowers_inv _ dL (by rwa [eL])⟩, ?_⟩
    · rwa [ev _ (by decide) (by decide)]
    · rwa [ev _ (by decide) (by decide)]
    · rw [evalWithPowers_mul, evalWithPowers_mul, evalWithPowers_mul, evalWithPowers_inv K, eL]
      congr 1
      congr 1
      · congr 1
        change P.pow _ _ = P.pow _ _
        simp only [evalWithPowers_mul, evalWithPowers_add, evalWithPowers_inv K, evalWithPowers_int, ev _ (show "G" ≠ "x" by decide) (by decide), ev _ (show "f" ≠ "x" by decide) (by decide), ev _ (show "h" ≠ "x" by decide) (by decide), ev _ (show "c" ≠ "x" by decide) (by decide), ev _ (show "g" ≠ "x" by decide) (by decide), ev _ (show "d" ≠ "x" by decide) (by decide)]
        push_cast
        rw [neg_one_mul]
      · change P.pow _ _ = P.pow _ _
        simp only [evalWithPowers_mul, evalWithPowers_add, evalWithPowers_inv K, evalWithPowers_int, ev _ (show "H" ≠ "x" by decide) (by decide), ev _ (show "r" ≠ "x" by decide) (by decide), ev _ (show "t" ≠ "x" by decide) (by decide), ev _ (show "c" ≠ "x" by decide) (by decide), ev _ (show "s" ≠ "x" by decide) (by decide), ev _ (show "d" ≠ "x" by decide) (by decide)]
        push_cast
        rw [neg_one_mul]
  · dsimp only
    rw [hy v]
    exact ⟨d₃, d₄⟩
  · dsimp only
    rw [hy v]
    have e₅ : evalWithPowers I P (Function.update env "x" v) (.pow (.var "G") (.app2 .mul (.var "h")
        (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) =
        I.exp (env "h" * (env "f" + env "g" * v) * I.ln (env "G")) := by
      change P.pow _ _ = _
      simp only [evalWithPowers_mul, evalWithPowers_add, ux, uv v _ (show "G" ≠ "x" by decide), uv v _ (show "h" ≠ "x" by decide), uv v _ (show "f" ≠ "x" by decide), uv v _ (show "g" ≠ "x" by decide), X.exp_ln _ _ hG]
    have e₆ : evalWithPowers I P (Function.update env "x" v) (.pow (.var "H") (.app2 .mul (.var "t")
        (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x"))))) =
        I.exp (env "t" * (env "r" + env "s" * v) * I.ln (env "H")) := by
      change P.pow _ _ = _
      simp only [evalWithPowers_mul, evalWithPowers_add, ux, uv v _ (show "H" ≠ "x" by decide), uv v _ (show "t" ≠ "x" by decide), uv v _ (show "r" ≠ "x" by decide), uv v _ (show "s" ≠ "x" by decide), X.exp_ln _ _ hH]
    change evalWithPowers I P _ (.app2 .mul (.app2 .mul _ _) _) = _ * (evalWithPowers I P _ (.app2 .mul _ _) * _)
    rw [evalWithPowers_mul, evalWithPowers_mul, e₅, e₆, m₁]
    erw [evalWithPowers_mul, e₃, e₄]
    rw [X.exp_ln _ _ hG, X.exp_ln _ _ hH, zpow_sub_one₀ hy₀]
    generalize I.exp (env "e" * (env "c" + env "d" * v) * I.ln (env "F") * (q.den : 𝕜)⁻¹) = Y at *
    field_simp

theorem rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution.heads rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution.heads, Heads.denominator, Heads.numerator], fun E hE => rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (ConstantBasePowerLaws.realWithHeads E)
    (hE Heads.denominator (by simp [rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution.heads]) _ rfl)
    (hE Heads.numerator (by simp [rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution.heads]) _ rfl)⟩

theorem rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution.heads rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F", "G", "H"] ["e", "h", "t"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution.heads, Heads.denominator, Heads.numerator], fun E hE => rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (ConstantBasePowerLaws.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution.heads]) _ rfl)
    (hE Heads.numerator (by simp [rubi02_03Rule064TwoExpsTimesPowerOfLinearInExpSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
