module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules001To022WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsIntegerOrderTransferBetweenFactors

@[expose] public section
noncomputable section

/-! # Transfer powers across a common-root factorization -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The quadratic power determines the branch conditions; the affine order itself is unrestricted. -/
def rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions : CalculusRule :=
  { rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:1"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
      .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
      .or (.int (.var "p")) (.gt (.var "c") (.int 0)), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

theorem rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions.conditions rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions.body rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions.result rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions, rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, H3, H4⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hs_1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x)
      * (c + d * x) := by field_simp; ring
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(b * c) / d ^ 2) ∧ I.lt 0 c) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · rw [show -(b * c) / d ^ 2 = (-(b * c ^ 2) / d ^ 2) * c⁻¹ by (field_simp)]
      exact (L.lt_mul _ _ hHo1 (L.lt_inv _ hHo2))
    · exact hHo2
  have hj1 := L.conj (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) (c + d * x) (-(b
      * c) / d ^ 2) c p hc_1 (by field_simp; ring)
  have hj1d := hj1.1.1 (by rw [← hs_1]; exact H11)
  have hp1 : P.powDefined (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p ∧ P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) p = P.pow (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) p * P.pow (c + d * x) p :=
      ⟨H11, by rw [hs_1, hj1.2 (by rw [← hs_1]; exact H11)]⟩
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c + d * x) (e := n + p) (r := P.pow (c + d * x) n * P.pow (c + d
      * x) p) 1 1 0 H10 hj1d.2
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨H9, hp2.1⟩, ⟨H3, H4⟩, hj1d.1⟩, ?_⟩
  ring

theorem rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions_holds_real :
    rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions_holds_of_laws InterpretationLawsNearPoint.real

example :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 0 else if k = "m" then 0 else if k = "p" then 1 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions.body := by
  norm_num [rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions, rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions_holds_complex :
    rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions_holds_of_laws InterpretationLawsNearPoint.complex

example :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 0 else if k = "m" then 0 else if k = "p" then 1 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions.body := by
  norm_num [rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingWithFactorConditions, rubi01_01_02_08Rule001XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

/-- The transfer uses an integer shift of the quadratic order; it does not require half-integer powers. -/
def rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder : CalculusRule :=
  { rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:48"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0), .int (.var "n"), .ne (.var "a") (.int 0)] }

theorem rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.conditions rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.body rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.result rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder, rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hrel, ⟨k, rfl⟩, ha⟩ := hc
  obtain ⟨⟨hX, hL⟩, hQ⟩ := hF
  obtain ⟨hQ', hR, hR0, hC, hA, hA0, hval⟩ :=
    transfer_quadratic_integer_order L k (P.pow x m) hrel ha hL hQ
  exact ⟨⟨⟨hX, hQ'⟩, hR, hR0⟩, ⟨hC, hA, hA0⟩, hval⟩


theorem rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_real :
    rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_of_laws InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 1 else if k = "m" then 0 else if k = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.conditions ∧
    TermIsDefined .real .real env rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.body := by
  norm_num [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder, rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_complex :
    rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "x" then 2 else if k = "n" then 1 else if k = "m" then 0 else if k = "p" then 0 else 1
    AllConditionsHold .complex .complex env rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder.body := by
  norm_num [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAtAnyIntegerOrder, rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
