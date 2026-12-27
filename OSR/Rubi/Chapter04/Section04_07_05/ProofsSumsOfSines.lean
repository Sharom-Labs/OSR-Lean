module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules001To085
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules012To083AndUnreleasedRule072
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.7.5: sums of sines with linear arguments -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting.conditions rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting.body rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting.result rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨h1, a0, -, b0, -⟩ := hc
  have hι : (b * a⁻¹) ^ 2 = -1 := by
    field_simp
    linear_combination h1
  have e : a * I.exp (-1 * a * b⁻¹ * (c + d * x)) = a * I.cos (c + d * x) + b * I.sin (c + d * x) := by
    rw [H.exp hι (v := -1 * a * b⁻¹ * (c + d * x)) (u := c + d * x) (by
      field_simp
      linear_combination -(c + d * x) * h1)]
    field_simp
  rw [e]
  exact ⟨⟨hF.1, b0, hF.2⟩, rfl⟩

theorem rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting.heads rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting.heads], fun E _ => rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting_holds_of_laws (.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi04_07_05Rule012SinPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule012SinPowerRewriting.conditions rubi04_07_05Rule012SinPowerRewriting.body rubi04_07_05Rule012SinPowerRewriting.result rubi04_07_05Rule012SinPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule012SinPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  obtain ⟨-, -, d0, -, h1, hq, -⟩ := hc
  obtain ⟨-, q, hq⟩ := hq
  simp only [evalWithPowers, Int.reduceNeg, Int.cast_neg, Int.cast_one, zpow_neg, zpow_ofNat, pow_one, L.pow.pow_neg_one] at hq
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" = p at *
  have hdd := L.pow.defined_neg_one d0
  obtain ⟨h₁, h₂⟩ := D [(q : 𝕜)]
  replace h₂ := h₂.2 ⟨q, rfl⟩
  have hN : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  simp only [L.pow.pow_neg_one, hq, h₁, Heads.ratValue?_cast, Rat.cast_natCast, Int.cast_natCast, Option.map_some, Option.getD_some]
  push_cast
  generalize (q.den : 𝕜) = N at *
  rw [show N * (c * N⁻¹ + d * x * N⁻¹) = c + d * x by field_simp,
    show N * f * (c * N⁻¹ + d * x * N⁻¹) * d⁻¹ = e + f * x by field_simp; linear_combination -h1]
  simp only [hN, d0, hdd, h₂, hF, not_false_eq_true, true_and, and_true, or_true]

theorem rubi04_07_05Rule012SinPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule012SinPowerRewriting.heads rubi04_07_05Rule012SinPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule012SinPowerRewriting.heads, Heads.denominator], fun E hE =>
    rubi04_07_05Rule012SinPowerRewriting_holds_of_laws (.realWithHeads E) (hE Heads.denominator (by simp [rubi04_07_05Rule012SinPowerRewriting.heads]) _ rfl)⟩

theorem rubi04_07_05Rule012SinPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule012SinPowerRewriting.heads rubi04_07_05Rule012SinPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule012SinPowerRewriting.heads, Heads.denominator], fun E hE =>
    rubi04_07_05Rule012SinPowerRewriting_holds_of_laws (.complexWithHeads E) (hE Heads.denominator (by simp [rubi04_07_05Rule012SinPowerRewriting.heads]) _ rfl)⟩

end OSR.Rubi
