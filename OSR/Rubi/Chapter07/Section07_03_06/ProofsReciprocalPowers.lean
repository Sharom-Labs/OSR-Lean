module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules001To011OfExpOfArctanhTimesPowersOfLinear
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules013To037OfExpOfArctanhTimesPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules067To088WithExpOfArccoth
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalPowerFactor

@[expose] public section

/-!
# Rubi section 7.3.6: reciprocals in front of and inside an exponential, with every exponent

The rules for a constant factor `u`, for `(c + d / x)^p e^(n arctanh(a x))` and the like.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Bool.and_false,
    Bool.false_eq_true, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, IsEmpty.forall_iff, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨-, ⟨k, rfl⟩, -, -, hd, -⟩ := hc
  obtain ⟨⟨hx, h⟩, hA⟩ := hF
  obtain ⟨h1, h2, h3, h4⟩ := InterpretationLaws.pow_add_mul_inv_eq_mul L k hx hd (L.pow.ne_zero _ _ h)
  exact ⟨⟨⟨⟨hd, h2⟩, hA⟩, h1⟩, h3,
    by linear_combination (u * I.exp (n * I.fn .arctanh (a * x))) * h4⟩

theorem rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real : rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.HoldsForAllExponents .real := rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_off_all_cuts : rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.HoldsOffAllCuts .complex := rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex : rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_off_all_cuts

theorem rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Bool.and_false,
    Bool.false_eq_true, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, IsEmpty.forall_iff, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨hc, k, rfl⟩ := hc
  obtain ⟨⟨hx, h⟩, hA⟩ := hF
  obtain ⟨h1, h2, h3, h4⟩ := InterpretationLaws.pow_add_mul_inv_sq_eq_mul L (s := -1 * a ^ 2) k
    (by linear_combination hc) hx (L.pow.ne_zero _ _ h)
  exact ⟨⟨⟨h1, h2⟩, hA⟩, h3,
    by linear_combination (u * I.exp (n * I.fn .arctanh (a * x))) * h4⟩

theorem rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real : rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.HoldsForAllExponents .real := rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_off_all_cuts : rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.HoldsOffAllCuts .complex := rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex : rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_off_all_cuts

theorem rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting.conditions rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting.body rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting.result rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Bool.and_false,
    Bool.false_eq_true, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, IsEmpty.forall_iff, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "u" = u at *
  obtain ⟨⟨h1, h2⟩, hA⟩ := hF
  have hc0 : c ≠ 0 := left_ne_zero_of_mul h2
  have h3 : a * c⁻¹ + b * x * c⁻¹ = (c * (a + b * x)⁻¹)⁻¹ := by
    rw [mul_inv, inv_inv]
    ring
  rw [h3]
  exact ⟨⟨⟨hc0, hc0⟩, hA⟩, rfl⟩

theorem rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting_holds_real : rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting.HoldsForAllExponents .real := rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting_holds_off_all_cuts : rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting.HoldsOffAllCuts .complex := rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting_holds_complex : rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting_holds_off_all_cuts

end OSR.Rubi
