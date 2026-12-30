module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter03.Section03_01_03.ProofsRule003BinomialPowerTimesLinearInLogOfXPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_03.ProofsRule010LinearPowerTimesPowerOfLinearInLogOfXPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_03.ProofsRules008To009OfPowerOfLinearInLogOfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_03.ProofsRules011To012OfLinearInLogOfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_03.ProofsRules013To021WithPowersOfLinearInLogOfX -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_01_03.RefutationsOfQuadraticWeightedLogsAtMovingCuts -- shake: keep (proof discovery)

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.conditions rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.body rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.result rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  have Hg1 := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hp1 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q *
      (d + e * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x ^ 2) (e := q + -1 * 1) (r := P.pow (d + e * x ^ 2) q *
      (d + e * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : 2 * q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn2 : 2 * q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨H1, hp3.1, H2, H3⟩, ⟨⟨⟨⟨⟨H1, H2, H3⟩, hn2⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H3 rfl⟩,
      ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn3 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hx3 : d + e * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H1)
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : 2 * q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_real : rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.HoldsForAllExponents .real := rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_of_laws InterpretationLaws.real .real .real

end OSR.Rubi
