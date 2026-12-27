module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.4 #15: rewriting as the same integral. -/
theorem rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.conditions
      rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.body rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.result
      rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_real : rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_complex : rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 3.4 #18: rewriting as the same integral. -/
theorem rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.conditions
      rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.body rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.result
      rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_real : rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_complex : rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = x ^ n`. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.conditions rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.body rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.result rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "r" = r, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨-, -, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := r + 1) (r := P.pow (f + g * x) r * (f + g
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := r + 1 + -1) (r := P.pow (f + g * x) r) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  have hn1 : r + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : g * (r + 1) ≠ 0 := by
    rw [show g * (r + 1) = g * (r + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, H11, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp1.1, ⟨H11, H12⟩, H13⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H12)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx3 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : r + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f + g * x) r = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) p = X3 at *
  generalize I.ln (c * X3) = X4 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : r + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.heads rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.heads], fun E _ =>
    rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.heads rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
