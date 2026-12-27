module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRule021
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConditionWeakening

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents : CalculusRule := { rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting with
  id := "integration.rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:36"
  conditions := [] }

noncomputable def rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents.heads : List HeadSemantics := rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.heads

theorem rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents.conditions rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents.body rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents.result rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents, rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨ha, hc⟩ := hF
  have hn := L.pow_neg_defined hc
  have he := L.pow_neg hc
  simp only [neg_one_mul, he, inv_inv]
  exact ⟨⟨ha, hn, inv_ne_zero (L.pow_ne hc)⟩, trivial⟩

theorem rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.conditions rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.body rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.result rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting, rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents]))
    (rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents_holds_of_laws L)

theorem rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents.heads rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents.heads, rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.heads], fun E _ => rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents.heads rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents.heads, rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.heads], fun E _ => rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.heads rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.heads], fun E _ => rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.heads rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting.heads], fun E _ => rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
