module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules045To056WithPowersOfQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerPowerShift


@[expose] public section
noncomputable section

/-! # Splitting the inverse hyperbolic weight over a quadratic denominator

The quadratic is split by shifting the monomial exponent by two. The inverse
hyperbolic factor is carried unchanged, with no integer or order tests.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem split_quadratic_denominator_of_shift
    {d e f x w R S : 𝕜} (he : e ≠ 0) (hq : d + e * x ^ 2 ≠ 0)
    (hshift : R = S * (f * x) ^ 2) :
    f ^ 2 * e⁻¹ * (S * w) + -1 * d * f ^ 2 * e⁻¹ * (S * w * (d + e * x ^ 2)⁻¹) =
      R * w * (d + e * x ^ 2)⁻¹ := by
  rw [hshift]
  field_simp
  ring

/-- The only explicit parameter condition is the nonzero divisor `e`. -/
def rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection : CalculusRule := { rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion with
  id := "integration.rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:53"
  description := "Rubi 4.17.3.0 7.3.4 #53, quadratic split without selection tests"
  conditions := [.ne (.var "e") (.int 0)] }

theorem rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection.conditions rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection.body
      rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection.result rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection, rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined,
    exprValue, assignmentWithIntegrals, Expr.closed, List.forall_mem_cons, List.not_mem_nil,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, neg_one_mul] at hc hF ⊢
  obtain ⟨⟨hm, hw⟩, hq⟩ := hF
  have hs := InterpretationLaws.pow_shift_int L hm (-2) (by norm_num :
    env "m" + (-2 : 𝕜) = env "m" + ((-2 : ℤ) : 𝕜))
  refine ⟨⟨⟨hs.1, hw⟩, ⟨hs.1, hw⟩, hq⟩, ⟨hc, hc⟩, ?_⟩
  have hshift := hs.2
  rw [zpow_neg, zpow_ofNat] at hshift
  have hn := pow_ne_zero 2 (L.pow.ne_zero _ _ hm)
  rw [← div_eq_mul_inv, eq_div_iff hn] at hshift
  simpa only [neg_one_mul, neg_mul, one_mul] using split_quadratic_denominator_of_shift (w := _) hc hq hshift.symm

theorem rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection_holds_real : rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection.HoldsForAllExponents .real :=
  rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection_holds_complex : rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection_holds_of_laws InterpretationLaws.complex

/-- The only explicit parameter condition is the nonzero divisor `e`. -/
def rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection : CalculusRule := { rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion with
  id := "integration.rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:46"
  description := "Rubi 4.17.3.0 7.3.4 #54, quadratic split without selection tests"
  conditions := [.ne (.var "e") (.int 0)] }

theorem rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection.conditions rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection.body
      rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection.result rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection, rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined,
    exprValue, assignmentWithIntegrals, Expr.closed, List.forall_mem_cons, List.not_mem_nil,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, neg_one_mul] at hc hF ⊢
  obtain ⟨⟨hm, hw⟩, hq⟩ := hF
  have hs := InterpretationLaws.pow_shift_int L hm (-2) (by norm_num :
    env "m" + (-2 : 𝕜) = env "m" + ((-2 : ℤ) : 𝕜))
  refine ⟨⟨⟨hs.1, hw⟩, ⟨hs.1, hw⟩, hq⟩, ⟨hc, hc⟩, ?_⟩
  have hshift := hs.2
  rw [zpow_neg, zpow_ofNat] at hshift
  have hn := pow_ne_zero 2 (L.pow.ne_zero _ _ hm)
  rw [← div_eq_mul_inv, eq_div_iff hn] at hshift
  simpa only [neg_one_mul, neg_mul, one_mul] using split_quadratic_denominator_of_shift (w := _) hc hq hshift.symm

theorem rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection_holds_real : rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection.HoldsForAllExponents .real :=
  rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection_holds_complex : rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection_holds_of_laws InterpretationLaws.complex

noncomputable def inverseHyperbolicQuadraticSplitSample : String → ℝ
  | "a" => 4
  | "b" => 2
  | "d" => 3
  | "e" => 2
  | "m" => -(1 / 2)
  | "p" => -(1 / 2)
  | _ => 1

private theorem artanh_half_pos_at_quadratic_split_sample : 0 < Real.artanh (1 / 2) := by
  rw [Real.artanh_eq_half_log (show (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 by constructor <;> norm_num)]
  norm_num
  positivity


theorem rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection_instance :
    (∀ c ∈ rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real inverseHyperbolicQuadraticSplitSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update inverseHyperbolicQuadraticSplitSample "x" (1 / 2)) rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection.body ∧
    ¬ (∀ c ∈ rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real inverseHyperbolicQuadraticSplitSample c) := by
  have hp : (0 : ℝ) < 4 + 2 * Real.artanh (1 / 2) := by
    have := artanh_half_pos_at_quadratic_split_sample
    positivity
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansionWithoutSelection, rubi07_03_04Rule053XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialExpansion, inverseHyperbolicQuadraticSplitSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Function.update,
      FieldInterpretation.real, PowerExtension.real]
  exact Or.inl hp

theorem rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection_instance :
    (∀ c ∈ rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real inverseHyperbolicQuadraticSplitSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update inverseHyperbolicQuadraticSplitSample "x" 2) rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection.body ∧
    ¬ (∀ c ∈ rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real inverseHyperbolicQuadraticSplitSample c) := by
  have hp : (0 : ℝ) < 4 + 2 * Real.artanh (1 / 2) := by
    have := artanh_half_pos_at_quadratic_split_sample
    positivity
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansionWithoutSelection, rubi07_03_04Rule054XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialExpansion, inverseHyperbolicQuadraticSplitSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Function.update,
      FieldInterpretation.real, PowerExtension.real]
  exact Or.inl hp

end OSR.Rubi
