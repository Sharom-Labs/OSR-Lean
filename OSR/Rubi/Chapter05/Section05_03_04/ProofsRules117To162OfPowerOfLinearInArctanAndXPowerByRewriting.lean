module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi05_03_04Rule162FunctionTimesPowerOfLinearInArctanUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule162FunctionTimesPowerOfLinearInArctanUnevaluated.heads rubi05_03_04Rule162FunctionTimesPowerOfLinearInArctanUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule162FunctionTimesPowerOfLinearInArctanUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi05_03_04Rule162FunctionTimesPowerOfLinearInArctanUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule162FunctionTimesPowerOfLinearInArctanUnevaluated.heads rubi05_03_04Rule162FunctionTimesPowerOfLinearInArctanUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule162FunctionTimesPowerOfLinearInArctanUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.conditions rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.body rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.result rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, -, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn1 : a + I.arctan (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c * x)) (e := (k2 : 𝕜)) (r := (a + I.arctan (c
      * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨H10, hp2.1⟩, H8, hp1.1⟩, ?_⟩
  ring

theorem rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.heads rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.heads], fun E _ => rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.heads rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.heads], fun E _ => rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.conditions rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.body rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.result rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, -, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn1 : a + I.arctan (c * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c * x)⁻¹) (e := (k2 : 𝕜)) (r := (a + I.arctan (c
      * x)⁻¹ * b) ^ k2) k2 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * I.arctan (c * x)⁻¹ = (a + I.arctan (c * x)⁻¹ * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨H10, H11⟩, hp2.1⟩, H8, hp1.1⟩, ?_⟩
  ring

theorem rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.heads rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.heads], fun E _ => rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.heads rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.heads], fun E _ => rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
