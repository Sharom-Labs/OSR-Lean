module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules032To079WithSinOrCosOfFunctionOrReciprocal
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Double-angle normalization with a positive factor of two

In both binomials the rewritten base is twice the original base. A positive
factor preserves the domain of every real or principal complex power. The
power of the monomial is untouched, even when that order is not integral.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The positive double-angle scale needs no order selection test. -/
def rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewritingAtAnyOrder : CalculusRule := { rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting with
  id := "integration.rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewritingAtAnyOrder"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:69"
  conditions := [] }

private theorem rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewritingAtAnyOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hpos : I.lt 0 (2 : 𝕜))
    (scale : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewritingAtAnyOrder.conditions rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewritingAtAnyOrder.body rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewritingAtAnyOrder.result
      rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewritingAtAnyOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewritingAtAnyOrder, rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have h1 : I.cos (2 * c + 2 * d * x) = 1 - 2 * I.sin (c + d * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (c + d * x)
  have h3 : 2 * a + b - b * I.cos (2 * c + 2 * d * x) = 2 * (a + b * I.sin (c + d * x) ^ 2) := by
    rw [h1]
    linear_combination 0 * h2
  rw [h3]
  obtain ⟨hp, hu, he⟩ := L.pow_scale scale two_ne_zero (.inr hpos) hF.2
  have hn := L.alg.ne_zero _ _ hp
  refine ⟨⟨hF.1, hu⟩, ⟨hp, hn⟩, ?_⟩
  rw [he]
  field_simp

theorem rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewritingAtAnyOrder_holds_real : rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewritingAtAnyOrder.HoldsForAllExponents .real :=
  rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewritingAtAnyOrder_holds_of_laws InterpretationLaws.real
    (by norm_num [FieldInterpretation.real]) (pow_defined_scale_real (E := FieldInterpretation.real.ext))

theorem rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewritingAtAnyOrder_holds_complex : rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewritingAtAnyOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule071XPowerTimesPowerOfQuadraticBinomialInSinRewritingAtAnyOrder_holds_of_laws InterpretationLaws.complex
    (by norm_num [FieldInterpretation.complex]) (pow_defined_scale_complex (E := FieldInterpretation.complex.ext))

/-- The positive double-angle scale needs no order selection test. -/
def rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewritingAtAnyOrder : CalculusRule := { rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting with
  id := "integration.rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewritingAtAnyOrder"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:70"
  conditions := [] }

private theorem rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewritingAtAnyOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hpos : I.lt 0 (2 : 𝕜))
    (scale : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewritingAtAnyOrder.conditions rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewritingAtAnyOrder.body rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewritingAtAnyOrder.result
      rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewritingAtAnyOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewritingAtAnyOrder, rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  have h1 : I.cos (2 * c + 2 * d * x) = 1 - 2 * I.sin (c + d * x) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    ring
  have h2 := L.fn.sq (c + d * x)
  have h3 : 2 * a + b + b * I.cos (2 * c + 2 * d * x) = 2 * (a + b * I.cos (c + d * x) ^ 2) := by
    rw [h1]
    linear_combination (-2 * b) * h2
  rw [h3]
  obtain ⟨hp, hu, he⟩ := L.pow_scale scale two_ne_zero (.inr hpos) hF.2
  have hn := L.alg.ne_zero _ _ hp
  refine ⟨⟨hF.1, hu⟩, ⟨hp, hn⟩, ?_⟩
  rw [he]
  field_simp

theorem rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewritingAtAnyOrder_holds_real : rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewritingAtAnyOrder.HoldsForAllExponents .real :=
  rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewritingAtAnyOrder_holds_of_laws InterpretationLaws.real
    (by norm_num [FieldInterpretation.real]) (pow_defined_scale_real (E := FieldInterpretation.real.ext))

theorem rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewritingAtAnyOrder_holds_complex : rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewritingAtAnyOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
  rubi04_07_09Rule072XPowerTimesPowerOfQuadraticBinomialInCosRewritingAtAnyOrder_holds_of_laws InterpretationLaws.complex
    (by norm_num [FieldInterpretation.complex]) (pow_defined_scale_complex (E := FieldInterpretation.complex.ext))

/-- The real source supplies either two positive trigonometric factors or an integral order. -/
def rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingOnSourcePowerDomain : CalculusRule := { rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting with
  id := "integration.rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingOnSourcePowerDomain"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:59"
  conditions := [.eq (.var "w") (.var "v")] }

theorem rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingOnSourcePowerDomain_holds_real : rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingOnSourcePowerDomain.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingOnSourcePowerDomain, rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    Int.reduceNegSucc, forall_const, zpow_neg_one, zpow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "u" = u, env "v" = v, env "w" = w, env "p" = p at *
  subst w
  obtain ⟨hh, hmul⟩ := RealRule.mul_rpow hF.1 hF.2
  obtain ⟨hp, hu, he⟩ := L.pow_scale (pow_defined_scale_real (E := FieldInterpretation.real.ext))
    two_ne_zero (.inr (by norm_num [FieldInterpretation.real])) hh
  rw [show FieldInterpretation.real.sin (2 * v) = 2 * (FieldInterpretation.real.sin v * FieldInterpretation.real.cos v) by rw [← mul_assoc]; exact Real.sin_two_mul v]
  have hn := L.alg.ne_zero _ _ hp
  refine ⟨hu, ⟨hp, hn⟩, ?_⟩
  rw [he, show PowerExtension.real.pow _ p = _ from hmul]
  field_simp <;> rfl

end OSR.Rubi
