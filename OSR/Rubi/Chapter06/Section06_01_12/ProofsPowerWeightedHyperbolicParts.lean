module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules001To074
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Integration by parts without splitting the scaled power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- In the remaining integrand keep the separate powers of `e*x` and `x`. -/
def rubi06_01_12Rule029XPowerTimesSinhOfBinomialReductionWithUnsplitScale : CalculusRule :=
  let arg : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))
  let scaled : Expr := .app2 .mul (.var "e") (.var "x")
  let raised : Expr := .app2 .add (.var "m") (.int 1)
  { rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction with
    id := "integration.rubi06_01_12Rule029XPowerTimesSinhOfBinomialReductionWithUnsplitScale"
    result := .app2 .mul (.pow raised (.int (-1))) (.app2 .add
      (.app2 .mul (.app2 .mul (.var "x") (.pow scaled (.var "m"))) (.app1 .sinh arg))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "n")) (.var "I1")))
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow scaled (.var "m")) (.pow (.var "x") (.var "n"))) (.app1 .cosh arg))]
    conditions := [.ne raised (.int 0)] }

private theorem rubi06_01_12Rule029XPowerTimesSinhOfBinomialReductionWithUnsplitScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule029XPowerTimesSinhOfBinomialReductionWithUnsplitScale.conditions rubi06_01_12Rule029XPowerTimesSinhOfBinomialReductionWithUnsplitScale.body
      rubi06_01_12Rule029XPowerTimesSinhOfBinomialReductionWithUnsplitScale.result rubi06_01_12Rule029XPowerTimesSinhOfBinomialReductionWithUnsplitScale.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_12Rule029XPowerTimesSinhOfBinomialReductionWithUnsplitScale) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_12Rule029XPowerTimesSinhOfBinomialReductionWithUnsplitScale, rubi06_01_12Rule029XPowerTimesSinhOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined,
    exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "n" = n, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hm, hn, _⟩ := hF
  have hm1 := L.shift (e := m + -1) (r := P.pow (e * x) m * (e * x)⁻¹) 1 (-1) hm rfl (by simp) (by simp)
  have hn1 := L.shift (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) hn rfl (by simp) (by simp)
  have hscale := L.pow.ne_zero _ _ hm
  have hx := L.pow.ne_zero _ _ hn
  have he := left_ne_zero_of_mul hscale
  have := L.sinh_defined (c + d * P.pow x n)
  have := L.cosh_defined (c + d * P.pow x n)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hm1.2, hn1.2]
  generalize hM : (m + 1) = M at *
  field_simp
  subst M
  ring

theorem rubi06_01_12Rule029XPowerTimesSinhOfBinomialReductionWithUnsplitScale_holds_real : rubi06_01_12Rule029XPowerTimesSinhOfBinomialReductionWithUnsplitScale.HoldsForAllExponents .real :=
  rubi06_01_12Rule029XPowerTimesSinhOfBinomialReductionWithUnsplitScale_holds_of_laws .real

theorem rubi06_01_12Rule029XPowerTimesSinhOfBinomialReductionWithUnsplitScale_holds_complex : rubi06_01_12Rule029XPowerTimesSinhOfBinomialReductionWithUnsplitScale.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule029XPowerTimesSinhOfBinomialReductionWithUnsplitScale_holds_of_laws .complex

/-- In the remaining integrand keep the separate powers of `e*x` and `x`. -/
def rubi06_01_12Rule030XPowerTimesCoshOfBinomialReductionWithUnsplitScale : CalculusRule :=
  let arg : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))
  let scaled : Expr := .app2 .mul (.var "e") (.var "x")
  let raised : Expr := .app2 .add (.var "m") (.int 1)
  { rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction with
    id := "integration.rubi06_01_12Rule030XPowerTimesCoshOfBinomialReductionWithUnsplitScale"
    result := .app2 .mul (.pow raised (.int (-1))) (.app2 .add
      (.app2 .mul (.app2 .mul (.var "x") (.pow scaled (.var "m"))) (.app1 .cosh arg))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "n")) (.var "I1")))
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow scaled (.var "m")) (.pow (.var "x") (.var "n"))) (.app1 .sinh arg))]
    conditions := [.ne raised (.int 0)] }

private theorem rubi06_01_12Rule030XPowerTimesCoshOfBinomialReductionWithUnsplitScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule030XPowerTimesCoshOfBinomialReductionWithUnsplitScale.conditions rubi06_01_12Rule030XPowerTimesCoshOfBinomialReductionWithUnsplitScale.body
      rubi06_01_12Rule030XPowerTimesCoshOfBinomialReductionWithUnsplitScale.result rubi06_01_12Rule030XPowerTimesCoshOfBinomialReductionWithUnsplitScale.integrals := by
  refine L.reduction_holds (derivative% rubi06_01_12Rule030XPowerTimesCoshOfBinomialReductionWithUnsplitScale) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReductionWithUnsplitScale, rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined,
    exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "n" = n, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hm, hn, _⟩ := hF
  have hm1 := L.shift (e := m + -1) (r := P.pow (e * x) m * (e * x)⁻¹) 1 (-1) hm rfl (by simp) (by simp)
  have hn1 := L.shift (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) hn rfl (by simp) (by simp)
  have hscale := L.pow.ne_zero _ _ hm
  have hx := L.pow.ne_zero _ _ hn
  have he := left_ne_zero_of_mul hscale
  have := L.cosh_defined (c + d * P.pow x n)
  have := L.sinh_defined (c + d * P.pow x n)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hm1.2, hn1.2]
  generalize hM : (m + 1) = M at *
  field_simp
  subst M
  ring

theorem rubi06_01_12Rule030XPowerTimesCoshOfBinomialReductionWithUnsplitScale_holds_real : rubi06_01_12Rule030XPowerTimesCoshOfBinomialReductionWithUnsplitScale.HoldsForAllExponents .real :=
  rubi06_01_12Rule030XPowerTimesCoshOfBinomialReductionWithUnsplitScale_holds_of_laws .real

theorem rubi06_01_12Rule030XPowerTimesCoshOfBinomialReductionWithUnsplitScale_holds_complex : rubi06_01_12Rule030XPowerTimesCoshOfBinomialReductionWithUnsplitScale.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule030XPowerTimesCoshOfBinomialReductionWithUnsplitScale_holds_of_laws .complex

end OSR.Rubi
