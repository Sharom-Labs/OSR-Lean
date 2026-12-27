module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078
public import OSR.Toolkit.ReciprocalPowerFactor
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 5.3.6: reciprocals in front of and inside an exponential, with every exponent

The rules for a constant factor `u`, for `(c + d / x)^p e^(n arctan(a x))` and the like.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting.conditions rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting.body rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting.result rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Bool.and_false,
    Bool.false_eq_true, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, IsEmpty.forall_iff, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨-, ⟨k, rfl⟩, -, -, hd, -⟩ := hc
  obtain ⟨⟨hx, h⟩, hA⟩ := hF
  obtain ⟨h1, h2, h3, h4⟩ := InterpretationLaws.pow_add_mul_inv_eq_mul L k hx hd (L.pow.ne_zero _ _ h)
  exact ⟨⟨⟨h1, hd, h2⟩, hA⟩, h3,
    by linear_combination (u * I.exp (n * I.arctan (a * x))) * h4⟩

theorem rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_off_all_cuts : rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting.HoldsOffAllCuts .complex := rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_complex : rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_off_all_cuts

theorem rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting.conditions rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting.body rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting.result rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Bool.and_false,
    Bool.false_eq_true, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, IsEmpty.forall_iff, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨hc, k, rfl⟩ := hc
  obtain ⟨⟨hx, h⟩, hA⟩ := hF
  obtain ⟨h1, h2, h3, h4⟩ := InterpretationLaws.pow_add_mul_inv_sq_eq_mul L (s := a ^ 2) k
    (by linear_combination hc) hx (L.pow.ne_zero _ _ h)
  exact ⟨⟨⟨h1, h2⟩, hA⟩, h3,
    by linear_combination (u * I.exp (n * I.arctan (a * x))) * h4⟩

theorem rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_real : rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting.HoldsForAllExponents .real := rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_of_laws InterpretationLaws.real

theorem rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_off_all_cuts : rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting.HoldsOffAllCuts .complex := rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_complex : rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_off_all_cuts

theorem rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting.conditions rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting.body rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting.result rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Bool.and_false,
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

theorem rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting_holds_real : rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting.HoldsForAllExponents .real := rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting_holds_of_laws InterpretationLaws.real

theorem rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting_holds_off_all_cuts : rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting.HoldsOffAllCuts .complex := rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting_holds_complex : rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting_holds_off_all_cuts

end OSR.Rubi
