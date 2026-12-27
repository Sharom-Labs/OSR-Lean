module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsRules001To007WithPowersOfQuadraticBinomial
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Weaker conditions for Rules001To007 -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions : CalculusRule := { rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion with
  id := "integration.rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r:4"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions.conditions rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions.body rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions.result rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions, rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have H4 := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn1 : I.root (c + d
      * x ^ 2) 2 ≠ 0 := fun h => H9 (by linear_combination I.root (a + b * x ^ 2) 2 * h)
  refine ⟨⟨⟨H7, H8, hn1⟩, ⟨H7, H8⟩, H9⟩, ⟨H4, H4⟩, ?_⟩
  have hn3 : I.root (a + b
      * x ^ 2) 2 ≠ 0 := fun h => H9 (by linear_combination I.root (c + d * x ^ 2) 2 * h)
  have hs1 := L.root_sq _ H7
  generalize I.root (a + b * x ^ 2) 2 = X1 at *
  generalize I.root (c + d * x ^ 2) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions_holds_real : rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions.HoldsForAllExponents .real := rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions_holds_complex : rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with
  id := "integration.rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:6"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.conditions rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.body rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.result rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q,
      env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, hn1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : a * b * 2 * (p + 1) ≠ 0 := by
    rw [show a * b * 2 * (p + 1) = 2 * a * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)) (hn1)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H8⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x ^ 2) q = X2 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_real : rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .real := rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_complex : rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate with
  id := "integration.rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:7"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.conditions rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.body
        rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.result rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions, rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q,
      env "e" = e, env "f" = f at *
  obtain ⟨H1, H8, hn2⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ 2) q) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : a * 2 * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show a * 2 * (b * c + -1 * a * d) * (p + 1) = (-2) * (a * d - b * c) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H1)) (hn2)
  refine ⟨⟨hp1.1, H10⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x ^ 2) q = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_real : rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
    rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_complex : rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
