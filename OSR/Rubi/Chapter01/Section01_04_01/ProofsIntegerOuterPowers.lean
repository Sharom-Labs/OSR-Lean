module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules006To080
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi §1.4.1: distributing an integer outer power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem nested_pow_int [CharZero 𝕜] (L : InterpretationLaws I P)
    {v n : 𝕜} (k : ℤ) (h : P.powDefined v n) :
    P.powDefined v (n * (k : 𝕜)) ∧ P.pow (P.pow v n) (k : 𝕜) = P.pow v (n * (k : 𝕜)) := by
  obtain ⟨hd, he⟩ := L.shift (e := n * (k : 𝕜)) (r := P.pow v n ^ k) k 0 h rfl (by push_cast; ring) (by simp)
  exact ⟨hd, (L.pow.pow_int _ _).trans he.symm⟩

/-- An integer outer power distributes with no restriction on the inner order. -/
def rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower : CalculusRule := { rubi01_04_01Rule007FunctionTimesLinearPowerRewriting with
  id := "integration.rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower"
  conditions := [.int (.var "p")] }

/-- This rewrite requires no interpreted heads. -/
def rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower.heads : List HeadSemantics := []

theorem rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower.conditions rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower.body rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower.result rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower, rubi01_04_01Rule007FunctionTimesLinearPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨hu, hn, -⟩ := hF
  obtain ⟨hd, he⟩ := nested_pow_int L k hn
  exact ⟨⟨hu, hd⟩, by rw [he]⟩


theorem rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower.heads rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower.heads], fun E _ => rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower.heads rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower.heads], fun E _ => rubi01_04_01Rule007FunctionTimesLinearPowerRewritingWithIntegerOuterPower_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- An integer outer power distributes with no restriction on the inner order. -/
def rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower : CalculusRule := { rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting with
  id := "integration.rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower"
  conditions := [.int (.var "p")] }

/-- This rewrite requires no interpreted heads. -/
def rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower.heads : List HeadSemantics := []

theorem rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower.conditions rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower.body rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower.result rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower, rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "r" = r, env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨⟨⟨hr, hu⟩, hp⟩, hf⟩ := hF
  obtain ⟨hd, he⟩ := nested_pow_int L k hr
  have hu₀ : I.ext.fn "Px" [x] ≠ 0 :=
    fun h => L.pow.ne_zero _ _ hp (by rw [h, mul_zero])
  rw [mul_comm (k : 𝕜) r]
  refine ⟨⟨⟨hd, hu, L.pow.int_defined _ k hu₀⟩, hf⟩, ?_⟩
  simp only [← he, L.pow.pow_int, mul_zpow]


theorem rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower.heads rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower.heads], fun E _ => rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower.heads rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower.heads], fun E _ => rubi01_04_01Rule030PowerOfProductOfXPowerAndPolynomialTimesFunctionRewritingWithIntegerOuterPower_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- An integer outer power distributes with no restriction on the inner order. -/
def rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower : CalculusRule := { rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower"
  conditions := [.int (.var "p")] }

/-- This rewrite requires no interpreted heads. -/
def rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower.heads : List HeadSemantics := []

theorem rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower.conditions rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower.body rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower.result rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower, rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨hu, hn, -⟩ := hF
  obtain ⟨hd, he⟩ := nested_pow_int L k hn
  exact ⟨⟨hu, hd⟩, by rw [he]⟩


theorem rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower.heads rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower.heads], fun E _ => rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower.heads rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower.heads], fun E _ => rubi01_04_01Rule079FunctionTimesQuadraticBinomialPowerRewritingWithIntegerOuterPower_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
