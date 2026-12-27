module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules097To107WithPowersOfXAndQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

/-! # Quadratic denominator shift with an unchanged inverse-angle weight -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Shift the monomial down by two and the binomial up by one. -/
def rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithNonzeroQuadraticCoefficient : CalculusRule :=
  { rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01 with
    id := "integration.rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithNonzeroQuadraticCoefficient"
    conditions := [.ne (.var "e") (.int 0)]
    description := "Expand the quadratic weight using integer shifts of arbitrary powers" }

private theorem rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithNonzeroQuadraticCoefficient_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithNonzeroQuadraticCoefficient.conditions rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithNonzeroQuadraticCoefficient.body rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithNonzeroQuadraticCoefficient.result rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithNonzeroQuadraticCoefficient.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithNonzeroQuadraticCoefficient, rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = variableC, env "p" = p at *
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp3 := L.shift (v := x) (e := variableM + -1 * 2)
    (r := P.pow x variableM * (x ^ 2)⁻¹) 1 (-2) H7 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 : P.powDefined (d + e * x ^ 2) (q + 1) :=
    L.pow.defined_of_eq_add_int 1 H8 (by push_cast; ring)
  refine ⟨⟨⟨⟨hp3.1, hp4⟩, H9, H10⟩, ⟨hp3.1, H8⟩, H9, H10⟩, ⟨hc, hc⟩, ?_⟩
  rw [hp3.2, L.pow.pow_add_one q (L.pow.ne_zero _ _ H8)]
  have hx := L.pow.ne_zero _ _ H7
  generalize P.pow x variableM = X1
  generalize P.pow (d + e * x ^ 2) q = X2
  generalize P.pow (a + b * I.fn .arctanh (variableC * x)) p = X3
  field_simp
  ring

theorem rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithNonzeroQuadraticCoefficient_holds_real : rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithNonzeroQuadraticCoefficient.HoldsForAllExponents .real := rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithNonzeroQuadraticCoefficient_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithNonzeroQuadraticCoefficient_holds_complex : rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithNonzeroQuadraticCoefficient.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithNonzeroQuadraticCoefficient_holds_of_laws InterpretationLaws.complex

/-- Shift the monomial down by two and the binomial up by one. -/
def rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithNonzeroQuadraticCoefficient : CalculusRule :=
  { rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion with
    id := "integration.rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithNonzeroQuadraticCoefficient"
    conditions := [.ne (.var "e") (.int 0)]
    description := "Expand the quadratic weight using integer shifts of arbitrary powers" }

private theorem rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithNonzeroQuadraticCoefficient_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithNonzeroQuadraticCoefficient.conditions rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithNonzeroQuadraticCoefficient.body rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithNonzeroQuadraticCoefficient.result rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithNonzeroQuadraticCoefficient.integrals :=
  rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01WithNonzeroQuadraticCoefficient_holds_of_laws L

theorem rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithNonzeroQuadraticCoefficient_holds_real : rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithNonzeroQuadraticCoefficient.HoldsForAllExponents .real := rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithNonzeroQuadraticCoefficient_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithNonzeroQuadraticCoefficient_holds_complex : rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithNonzeroQuadraticCoefficient.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithNonzeroQuadraticCoefficient_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
