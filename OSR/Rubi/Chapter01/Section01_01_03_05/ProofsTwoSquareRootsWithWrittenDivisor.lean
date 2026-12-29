module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_05.StatedRules001To018
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Two square roots with just the written coefficient divisor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The linear combination divides by `b` and uses the square of the first root. -/
def rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansionWithWrittenDivisor : CalculusRule :=
  { rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion with
    id := "integration.rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansionWithWrittenDivisor"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:4"
    conditions := [.ne (.var "b") (.int 0)] }

private theorem rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansionWithWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansionWithWrittenDivisor.conditions rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansionWithWrittenDivisor.body rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansionWithWrittenDivisor.result rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansionWithWrittenDivisor.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansionWithWrittenDivisor, rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d at *
  have H5 := hc
  obtain ⟨H8, ⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have hn1 : I.root (c + d
      * P.pow x n) 2 ≠ 0 := fun h => H13 (by linear_combination I.root (a + b * P.pow x n) 2 * h)
  refine ⟨⟨⟨⟨H8, H10⟩, ⟨H8, H12⟩, hn1⟩, ⟨⟨H8, H10⟩, H8, H12⟩, H13⟩, ⟨H5, H5⟩, ?_⟩
  have hn3 : I.root (a + b
      * P.pow x n) 2 ≠ 0 := fun h => H13 (by linear_combination I.root (c + d * P.pow x n) 2 * h)
  have hs1 := L.root_sq _ H10
  generalize P.pow x n = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(X1 * b) + X2 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansionWithWrittenDivisor_holds_real : rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansionWithWrittenDivisor.HoldsForAllExponents .real := rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansionWithWrittenDivisor_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansionWithWrittenDivisor_holds_complex : rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansionWithWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansionWithWrittenDivisor_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
