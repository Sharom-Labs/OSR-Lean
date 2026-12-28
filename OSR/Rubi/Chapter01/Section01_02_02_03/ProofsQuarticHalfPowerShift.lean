module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules099To100
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Introducing a square root into a quartic power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The half shift needs only a defined square root; a noninteger source power supplies it. -/
def rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder : CalculusRule := { rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:43"
  conditions := [.nint (.var "p")] }

noncomputable def rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder.conditions rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder.body rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder.result rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder, rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨hr, hn, hd, hv⟩ := L.pow_add_half_eq_mul_sqrt H hQ hc
  refine ⟨⟨⟨hr, hn⟩, hD, hd⟩, ?_⟩
  rw [hv]
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = r at hn ⊢
  field_simp


theorem rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder.heads rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder.heads], fun E _ => rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder.heads rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder.heads], fun E _ => rubi01_02_02_03Rule099QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingAtNonintegerQuarticOrder_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

/-- The half shift needs only a defined square root; a noninteger source power supplies it. -/
def rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder : CalculusRule := { rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting with
  id := "integration.rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:44"
  conditions := [.nint (.var "p")] }

noncomputable def rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder.conditions rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder.body rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder.result rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder, rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨hr, hn, hd, hv⟩ := L.pow_add_half_eq_mul_sqrt H hQ hc
  refine ⟨⟨⟨hr, hn⟩, hD, hd⟩, ?_⟩
  rw [hv]
  field_simp


theorem rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder.heads rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder.heads], fun E _ => rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder.heads rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder.heads], fun E _ => rubi01_02_02_03Rule100QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAtNonintegerQuarticOrder_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end OSR.Rubi
