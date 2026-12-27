module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules001To040
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Weaker conditions for Rules008To011 -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with
  id := "integration.rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:8"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)] }

theorem rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.conditions rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.body rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.result rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q,
      env "e" = e, env "f" = f at *
  obtain ⟨H3, H1⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H9, hp4.1⟩, ⟨⟨⟨hp1.1, H10⟩, mul_ne_zero (H3) (H1)⟩, mul_ne_zero (H3) (H1)⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x ^ 2) q = X2 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : 2 * (p + q + 1) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_real : rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .real := rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_complex : rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
