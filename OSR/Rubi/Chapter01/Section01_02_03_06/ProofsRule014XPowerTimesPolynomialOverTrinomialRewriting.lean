module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedRules009To026
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting.conditions rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting.body rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting.result rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, -, H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  exact ⟨⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩, rfl⟩

theorem rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting.heads rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting.heads rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_03_06Rule014XPowerTimesPolynomialOverTrinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
