module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules059To064OfXPowerAndBinomialPower
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public noncomputable section

/-! # Trinomial denominator expansions using same-base exponent doubling -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateForArbitraryDoubledOrder : CalculusRule := { rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateForArbitraryDoubledOrder"
    description := "Binomial over trinomial expansion with an arbitrary doubled order"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

theorem rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateForArbitraryDoubledOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateForArbitraryDoubledOrder.conditions rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateForArbitraryDoubledOrder.body rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateForArbitraryDoubledOrder.result rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateForArbitraryDoubledOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateForArbitraryDoubledOrder, rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, hD⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  rw [L.pow_two_mul H11] at H15 ⊢
  have hp3 := L.shift (v := d + e * P.pow x n) (e := q + 1) (r := P.pow (d + e * P.pow x n) q * (d + e
      * P.pow x n)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp3.2]
  refine ⟨⟨⟨H10, H11, H12⟩, ⟨⟨H10, H11, hp3.1⟩, H11⟩, ⟨H11, H14⟩, H15⟩, ⟨hD, hD⟩, ?_⟩
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) q = X3 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : a + b * X2 + c * X2 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateForArbitraryDoubledOrder_holds_real :
    rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateForArbitraryDoubledOrder.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateForArbitraryDoubledOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateForArbitraryDoubledOrder_holds_complex :
    rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateForArbitraryDoubledOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule059XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerateForArbitraryDoubledOrder_holds_of_laws InterpretationLaws.complex

def rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateForArbitraryDoubledOrder : CalculusRule := { rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateForArbitraryDoubledOrder"
    description := "Binomial over trinomial expansion with an arbitrary doubled order"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

theorem rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateForArbitraryDoubledOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateForArbitraryDoubledOrder.conditions rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateForArbitraryDoubledOrder.body rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateForArbitraryDoubledOrder.result rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateForArbitraryDoubledOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateForArbitraryDoubledOrder, rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, hD⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  rw [L.pow_two_mul H9] at H12 ⊢
  have hp3 := L.shift (v := d + e * P.pow x n) (e := q + 1) (r := P.pow (d + e * P.pow x n) q * (d + e
      * P.pow x n)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp3.2]
  refine ⟨⟨⟨H8, H9, H10⟩, ⟨⟨H8, H9, hp3.1⟩, H9⟩, H11, H12⟩, ⟨hD, hD⟩, ?_⟩
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) q = X3 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : a + c * X2 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateForArbitraryDoubledOrder_holds_real :
    rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateForArbitraryDoubledOrder.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateForArbitraryDoubledOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateForArbitraryDoubledOrder_holds_complex :
    rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateForArbitraryDoubledOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule060XPowerTimesBinomialPowerOverBinomialExpansionNondegenerateForArbitraryDoubledOrder_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
