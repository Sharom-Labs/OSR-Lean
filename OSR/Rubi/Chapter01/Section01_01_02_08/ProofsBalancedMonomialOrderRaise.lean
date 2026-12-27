module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Raise the monomial order under the two algebraic balances -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Retain the algebraic balance and definedness conditions of the recurrence. -/
def rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions : CalculusRule :=
  { rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:131"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
      .eq (.app2 .add (.var "n") (.var "p")) (.int 1),
      .ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions.conditions rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions.body rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions.result rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions, rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hbal, hn, hb, hm⟩ := hc
  obtain ⟨⟨hX, hC⟩, hQ⟩ := hF
  obtain rfl : n = 1 - p := by linear_combination hn
  have he := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hX)).1
  have hC0 := L.pow.ne_zero _ _ hC
  have hX1 := L.shift (v := e*x) (e := m+1) (r := P.pow (e*x) m * (e*x)) 1 1 hX rfl
    (by push_cast; ring) (by simp)
  have hX0 := L.shift (v := e*x) (e := m+1 + -1) (r := P.pow (e*x) m) 1 0 hX rfl
    (by push_cast; ring) (by simp)
  have hQ1 := L.shift (v := a+b*x^2) (e := p+1) (r := P.pow (a+b*x^2) p * (a+b*x^2)) 1 1 hQ rfl
    (by push_cast; ring) (by simp)
  have hQ0 := L.shift (v := a+b*x^2) (e := p+1 + -1) (r := P.pow (a+b*x^2) p) 1 0 hQ rfl
    (by push_cast; ring) (by simp)
  have hC2 := L.shift (v := c+d*x) (e := 1-p + -1*2) (r := P.pow (c+d*x) (1-p) * ((c+d*x)^2)⁻¹) 1 (-2) hC rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  have hC3 := L.shift (v := c+d*x) (e := 1-p + -1*2 + -1) (r := P.pow (c+d*x) (1-p) * ((c+d*x)^3)⁻¹) 1 (-3) hC rfl
    (by push_cast; ring) (by simp [zpow_neg, zpow_ofNat])
  have hC1 := L.shift (v := c+d*x) (e := 1-p + -1*1) (r := P.pow (c+d*x) (1-p) * (c+d*x)⁻¹) 1 (-1) hC rfl
    (by push_cast; ring) (by simp)
  simp only [hX1.2, hX0.2, hQ1.2, hQ0.2, hC1.2, hC2.2, hC3.2]
  refine ⟨⟨⟨hX1.1, hC1.1⟩, hQ⟩, ⟨⟨⟨⟨hX1.1, hC2.1⟩, hQ1.1⟩, mul_ne_zero (mul_ne_zero hb he) hm⟩,
    mul_ne_zero he hm⟩, ?_⟩
  generalize P.pow (a+b*x^2) p = Q
  generalize P.pow (e*x) m = X
  generalize P.pow (c+d*x) (1-p) = C
  generalize hL : c+d*x = z at hC0 ⊢
  field_simp
  subst z
  ring_nf at hbal ⊢
  linear_combination (norm := ring_nf) (d * X * C * Q * x * (1+3*p) - C * Q * X * (c*m+c + d*x*(m+2*p+1))) * hbal

theorem rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions_holds_real :
    rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions_holds_of_laws .real

example :
    let env : String → ℝ := fun k =>
      if k = "a" then -1 else if k = "m" then 1/3 else if k = "n" then 2/3
      else if k = "p" then 1/3 else if k = "x" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions.body := by
  norm_num [rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions, rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions_holds_complex :
    rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions_holds_of_laws .complex

example :
    let env : String → ℂ := fun k =>
      if k = "a" then -1 else if k = "m" then 1/3 else if k = "n" then 2/3
      else if k = "p" then 1/3 else if k = "x" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions.body := by
  norm_num [rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionWithBalanceConditions, rubi01_01_02_08Rule067XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
