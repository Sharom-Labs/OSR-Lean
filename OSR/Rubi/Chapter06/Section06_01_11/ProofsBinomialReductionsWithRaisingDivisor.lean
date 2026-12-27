module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter06.Section06_01_11.StatedRules001To022
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Binomial reductions with a nonzero raising divisor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem defined_add_one_and_value [CharZero 𝕜] (L : InterpretationLaws I P) {u p : 𝕜}
    (h : P.powDefined u p) : P.powDefined u (p + 1) ∧ P.pow u (p + 1) = P.pow u p * u :=
  L.shift 1 1 h rfl (by simp) (by simp)

/-- The only parameter condition is the nonzero binomial raising divisor. -/
def rubi06_01_11Rule003BinomialPowerTimesSinhReductionWithRaisingDivisor : CalculusRule := { rubi06_01_11Rule003BinomialPowerTimesSinhReduction with
  id := "integration.rubi06_01_11Rule003BinomialPowerTimesSinhReductionWithRaisingDivisor"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

private theorem rubi06_01_11Rule003BinomialPowerTimesSinhReductionWithRaisingDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule003BinomialPowerTimesSinhReductionWithRaisingDivisor.conditions rubi06_01_11Rule003BinomialPowerTimesSinhReductionWithRaisingDivisor.body
      rubi06_01_11Rule003BinomialPowerTimesSinhReductionWithRaisingDivisor.result rubi06_01_11Rule003BinomialPowerTimesSinhReductionWithRaisingDivisor.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_11Rule003BinomialPowerTimesSinhReductionWithRaisingDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_11Rule003BinomialPowerTimesSinhReductionWithRaisingDivisor, rubi06_01_11Rule003BinomialPowerTimesSinhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined,
    exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, neg_one_mul] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨hn, hp⟩, _⟩ := hF
  have hneg := L.pow_neg_defined hn
  have hnv := L.pow_neg hn
  have hx := L.pow_ne hn
  have hx0 := L.pow.ne_zero _ _ hn
  have hp1 := defined_add_one_and_value L hp
  have hn1 := L.shift (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) hn rfl (by simp) (by simp)
  have hp0 : p + 1 + -1 = p := by ring
  have hshift := defined_add_one_and_value L hneg
  have hdown : -n + 1 + -1 = -n := by ring
  simp only [hdown, hp0, hshift.2, hnv, hp1.2, hn1.2]
  have := L.sinh_defined (c + d * x)
  have := L.cosh_defined (c + d * x)
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = N at *
  generalize P.pow (a + b * N) p = B
  generalize I.fn .sinh (c + d * x) = H
  generalize I.fn .cosh (c + d * x) = G
  generalize hD : b * n * (p + 1) = D at *
  field_simp
  subst D
  ring

theorem rubi06_01_11Rule003BinomialPowerTimesSinhReductionWithRaisingDivisor_holds_real : rubi06_01_11Rule003BinomialPowerTimesSinhReductionWithRaisingDivisor.HoldsForAllExponents .real :=
  rubi06_01_11Rule003BinomialPowerTimesSinhReductionWithRaisingDivisor_holds_of_laws .real

theorem rubi06_01_11Rule003BinomialPowerTimesSinhReductionWithRaisingDivisor_holds_complex : rubi06_01_11Rule003BinomialPowerTimesSinhReductionWithRaisingDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule003BinomialPowerTimesSinhReductionWithRaisingDivisor_holds_of_laws .complex

/-- The only parameter condition is the nonzero binomial raising divisor. -/
def rubi06_01_11Rule004BinomialPowerTimesCoshReductionWithRaisingDivisor : CalculusRule := { rubi06_01_11Rule004BinomialPowerTimesCoshReduction with
  id := "integration.rubi06_01_11Rule004BinomialPowerTimesCoshReductionWithRaisingDivisor"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

private theorem rubi06_01_11Rule004BinomialPowerTimesCoshReductionWithRaisingDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule004BinomialPowerTimesCoshReductionWithRaisingDivisor.conditions rubi06_01_11Rule004BinomialPowerTimesCoshReductionWithRaisingDivisor.body
      rubi06_01_11Rule004BinomialPowerTimesCoshReductionWithRaisingDivisor.result rubi06_01_11Rule004BinomialPowerTimesCoshReductionWithRaisingDivisor.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_11Rule004BinomialPowerTimesCoshReductionWithRaisingDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_11Rule004BinomialPowerTimesCoshReductionWithRaisingDivisor, rubi06_01_11Rule004BinomialPowerTimesCoshReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined,
    exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, neg_one_mul] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨hn, hp⟩, _⟩ := hF
  have hneg := L.pow_neg_defined hn
  have hnv := L.pow_neg hn
  have hx := L.pow_ne hn
  have hx0 := L.pow.ne_zero _ _ hn
  have hp1 := defined_add_one_and_value L hp
  have hn1 := L.shift (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) hn rfl (by simp) (by simp)
  have hp0 : p + 1 + -1 = p := by ring
  have hshift := defined_add_one_and_value L hneg
  have hdown : -n + 1 + -1 = -n := by ring
  simp only [hdown, hp0, hshift.2, hnv, hp1.2, hn1.2]
  have := L.cosh_defined (c + d * x)
  have := L.sinh_defined (c + d * x)
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = N at *
  generalize P.pow (a + b * N) p = B
  generalize I.fn .cosh (c + d * x) = H
  generalize I.fn .sinh (c + d * x) = G
  generalize hD : b * n * (p + 1) = D at *
  field_simp
  subst D
  ring

theorem rubi06_01_11Rule004BinomialPowerTimesCoshReductionWithRaisingDivisor_holds_real : rubi06_01_11Rule004BinomialPowerTimesCoshReductionWithRaisingDivisor.HoldsForAllExponents .real :=
  rubi06_01_11Rule004BinomialPowerTimesCoshReductionWithRaisingDivisor_holds_of_laws .real

theorem rubi06_01_11Rule004BinomialPowerTimesCoshReductionWithRaisingDivisor_holds_complex : rubi06_01_11Rule004BinomialPowerTimesCoshReductionWithRaisingDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule004BinomialPowerTimesCoshReductionWithRaisingDivisor_holds_of_laws .complex

/-- The only parameter condition is the nonzero binomial raising divisor. -/
def rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReductionWithRaisingDivisor : CalculusRule := { rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction with
  id := "integration.rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReductionWithRaisingDivisor"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

private theorem rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReductionWithRaisingDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReductionWithRaisingDivisor.conditions rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReductionWithRaisingDivisor.body
      rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReductionWithRaisingDivisor.result rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReductionWithRaisingDivisor.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReductionWithRaisingDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReductionWithRaisingDivisor, rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined,
    exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, neg_one_mul] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨⟨hm, hn, hp⟩, _⟩ := hF
  have hneg := L.pow_neg_defined hn
  have hnv := L.pow_neg hn
  have hx := L.pow_ne hn
  have hx0 := L.pow.ne_zero _ _ hn
  have hp1 := defined_add_one_and_value L hp
  have hn1 := L.shift (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) hn rfl (by simp) (by simp)
  have hp0 : p + 1 + -1 = p := by ring
  have hsub := L.alg.add _ _ _ hm hneg
  have hshift := defined_add_one_and_value L hsub.1
  have hdown : m + -n + 1 + -1 = m + -n := by ring
  simp only [hdown, hp0, hshift.2, hsub.2, hnv, hp1.2, hn1.2]
  have := L.sinh_defined (c + d * x)
  have := L.cosh_defined (c + d * x)
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = N at *
  generalize P.pow (a + b * N) p = B
  generalize I.fn .sinh (c + d * x) = H
  generalize I.fn .cosh (c + d * x) = G
  generalize hD : b * n * (p + 1) = D at *
  field_simp
  subst D
  ring

theorem rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReductionWithRaisingDivisor_holds_real : rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReductionWithRaisingDivisor.HoldsForAllExponents .real :=
  rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReductionWithRaisingDivisor_holds_of_laws .real

theorem rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReductionWithRaisingDivisor_holds_complex : rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReductionWithRaisingDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule015XPowerTimesBinomialPowerTimesSinhReductionWithRaisingDivisor_holds_of_laws .complex

/-- The only parameter condition is the nonzero binomial raising divisor. -/
def rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReductionWithRaisingDivisor : CalculusRule := { rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction with
  id := "integration.rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReductionWithRaisingDivisor"
  conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

private theorem rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReductionWithRaisingDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReductionWithRaisingDivisor.conditions rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReductionWithRaisingDivisor.body
      rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReductionWithRaisingDivisor.result rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReductionWithRaisingDivisor.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReductionWithRaisingDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReductionWithRaisingDivisor, rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined,
    exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, neg_one_mul] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨⟨hm, hn, hp⟩, _⟩ := hF
  have hneg := L.pow_neg_defined hn
  have hnv := L.pow_neg hn
  have hx := L.pow_ne hn
  have hx0 := L.pow.ne_zero _ _ hn
  have hp1 := defined_add_one_and_value L hp
  have hn1 := L.shift (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) hn rfl (by simp) (by simp)
  have hp0 : p + 1 + -1 = p := by ring
  have hsub := L.alg.add _ _ _ hm hneg
  have hshift := defined_add_one_and_value L hsub.1
  have hdown : m + -n + 1 + -1 = m + -n := by ring
  simp only [hdown, hp0, hshift.2, hsub.2, hnv, hp1.2, hn1.2]
  have := L.cosh_defined (c + d * x)
  have := L.sinh_defined (c + d * x)
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = N at *
  generalize P.pow (a + b * N) p = B
  generalize I.fn .cosh (c + d * x) = H
  generalize I.fn .sinh (c + d * x) = G
  generalize hD : b * n * (p + 1) = D at *
  field_simp
  subst D
  ring

theorem rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReductionWithRaisingDivisor_holds_real : rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReductionWithRaisingDivisor.HoldsForAllExponents .real :=
  rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReductionWithRaisingDivisor_holds_of_laws .real

theorem rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReductionWithRaisingDivisor_holds_complex : rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReductionWithRaisingDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule016XPowerTimesBinomialPowerTimesCoshReductionWithRaisingDivisor_holds_of_laws .complex

end OSR.Rubi
