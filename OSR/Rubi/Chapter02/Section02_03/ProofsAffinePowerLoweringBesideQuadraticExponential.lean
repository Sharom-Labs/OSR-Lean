module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter02.Section02_03.StatedRules001To035OfExpOfLinearOrBinomialInLinear
public import OSR.Toolkit.ExponentialBase
import Mathlib.Data.String.Basic
import OSR.Toolkit.IntegerLiterals -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Exponential identities with their value conditions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed identity without its rule-selection tests. -/
def rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions : CalculusRule := { rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction with
  id := "integration.rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0), .ne (.var "d") (.int 0),
    .ne (.app1 .ln (.var "F")) (.int 0)] }

theorem rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.conditions rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.body rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.result rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions, rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  obtain ⟨H3, H4, hlog, hn2⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := e + f * x) (e := m + -1 * 1) (r := P.pow (e + f * x) m * (e + f
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := m + -1 * 1 + -1) (r := P.pow (e + f * x) m * ((e + f
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := m + -1 * 2) (r := P.pow (e + f * x) m * ((e + f
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : b * d ^ 2 ≠ 0 := by
    rw [show b * d ^ 2 = b * d ^ 2 by ring]
    exact mul_ne_zero (H3) (pow_ne_zero _ H4)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a + b * c ^ 2) (2 * b * c * d) (b * d ^ 2) x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr hn1)
  have hn3 : 2 * b * d ^ 2 * I.ln F ≠ 0 := by
    rw [show 2 * b * d ^ 2 * I.ln F = 2 * b * I.ln F * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn2)) (pow_ne_zero _ H4)
  refine ⟨⟨⟨hp1.1, H7⟩, hp3.1, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, hb1, hn3⟩, H4⟩, hb1, hn3⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ?_⟩
  have hx1 : e + f * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (e + f * x) m = X1 at *
  generalize P.pow F (a + b * (c + d * x) ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : e + f * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions_holds_real : rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions_holds_off_all_cuts : rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.HoldsOffAllCuts .complex := rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex
    (.complex .none)

open OSR.Calculus in
/-- `rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditionsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions.withConstantsOffCut with id := "integration.rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditionsWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditionsWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditionsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditionsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditionsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditionsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReductionWithDenominatorConditions_holds_off_all_cuts

end OSR.Rubi
