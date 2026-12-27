module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules042To057OfTwoFactorsOfLinearInLogOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.3 #36: rewriting as the same integral. -/
theorem rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated.conditions
      rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated.body rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated.result
      rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "m" = m, env "n" = n, env "p" = p, env
    "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated_holds_real : rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated_holds_complex : rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_03Rule046TwoPowersOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.conditions rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.body rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.result rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "f" = f, env "g" = g at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨H7, H10⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨H7, H10⟩, H7, H10⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H10 rfl, fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H7)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d + e * x) n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.heads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.heads], fun E _ =>
    rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.heads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.conditions rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.body
        rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.result rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "f" = f, env "g" = g at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨H7, H10⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨H7, H10⟩, H7, H10⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H10 rfl, fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H7)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (d + e * x) n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.heads], fun E _ =>
    rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule044TwoFactorsOfLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.conditions rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.body rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.result rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "f" = f, env "g" = g, env "h" = h₀, env "i" = i, env "j" = j,
      env "m" = m at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12⟩, H13, H14⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := i + j * x) (e := m + -1) (r := P.pow (i + j * x) m * (i + j
      * x)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * x) n)) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hz1 : (a + b * I.ln (c * P.pow (d + e * x) n)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * x) n)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x) n))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e * x) n)) ^ k1 * (a + b
      * I.ln (c * P.pow (d + e * x) n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz1)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e * x) n)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * x) n)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x) n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz1)
  simp only [hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨⟨⟨H10, H11⟩, hp3.1⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨H10, H11⟩, hp5.1⟩, H13, H14⟩,
      (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨⟨H10, H11⟩, hp3.1⟩, H13, H14⟩, fun _ => FunctionHasDerivativeAt.ln lc H11 rfl,
      fun _ => FunctionHasDerivativeAt.ln lc H14 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : P.pow (i + j * x) m ≠ 0 := (L.pow_ne H13)
  have hx3 : a + b * I.ln (c * P.pow (d + e * x) n) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx5 : i + j * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow (d + e * x) n = X1 at *
  generalize P.pow (i + j * x) m = X2 at *
  generalize I.ln (c * X1) = X3 at *
  generalize (a + b * X3) ^ k1 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize eD1 : a + b * X3 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : i + j * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.heads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.heads], fun E _ =>
    rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.heads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.conditions rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.body
        rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.result rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "f" = f, env "g" = g, env "h" = h₀, env "i" = i, env "j" = j,
      env "m" = m at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12⟩, H13, H14⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := i + j * x) (e := m + -1) (r := P.pow (i + j * x) m * (i + j
      * x)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * x) n)) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hz1 : (a + b * I.ln (c * P.pow (d + e * x) n)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * x) n)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x) n))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e * x) n)) ^ k1 * (a + b
      * I.ln (c * P.pow (d + e * x) n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz1)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e * x) n)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * x) n)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x) n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz1)
  simp only [hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨⟨⟨H10, H11⟩, hp3.1⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨H10, H11⟩, hp5.1⟩, H13, H14⟩,
      (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨⟨H10, H11⟩, hp3.1⟩, H13, H14⟩, fun _ => FunctionHasDerivativeAt.ln lc H11 rfl,
      fun _ => FunctionHasDerivativeAt.ln lc H14 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : P.pow (i + j * x) m ≠ 0 := (L.pow_ne H13)
  have hx3 : a + b * I.ln (c * P.pow (d + e * x) n) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx5 : i + j * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow (d + e * x) n = X1 at *
  generalize P.pow (i + j * x) m = X2 at *
  generalize I.ln (c * X1) = X3 at *
  generalize (a + b * X3) ^ k1 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize eD1 : a + b * X3 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : i + j * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads], fun E _ =>
    rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule045PowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
