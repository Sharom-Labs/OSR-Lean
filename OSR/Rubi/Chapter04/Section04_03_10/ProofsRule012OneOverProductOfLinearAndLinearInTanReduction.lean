module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.NoInstance
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.BranchCutShapes

@[expose] public section
noncomputable section

/-! Variants of rules in section 4.3.10 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction` with a change: only points x are taken where c + d x is not a real number ≤ 0
(`offCutComplex`), and the condition d ≠ 0 is added, since the result divides by d. Without it: over
ℂ the printed result is not continuous across the cut of ln(c + d x), although the integrand is
differentiable there. -/
def rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts : CalculusRule := {rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction with
  id := rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction.id ++ "AwayFromBranchCuts"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0), .ne (.var "d") (.int 0)]
  offCutComplex := [.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))]}

/-- The heads `rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts.conditions
      (.app2 .add (.app2 .mul (.int 0) (.app1 .ln (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x"))))) rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts.body)
      rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts.result rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts, rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hab, hd⟩ := hc
  have hu : c + d * x ≠ 0 := left_ne_zero_of_mul hF.2.2
  have hv : a + b * I.tan (e + f * x) ≠ 0 := right_ne_zero_of_mul hF.2.2
  have ha : a ≠ 0 := fun h => hv (by
    have hb : b = 0 := (pow_eq_zero_iff two_ne_zero).1 (by rw [h] at hab; linear_combination hab)
    rw [h, hb]
    ring)
  have hb : b ≠ 0 := fun h => ha ((pow_eq_zero_iff two_ne_zero).1 (by
    rw [h] at hab
    linear_combination hab))
  have ht : I.tanDefined (e + f * x) := by tauto
  have hC := L.fn.tan_ne _ ht
  obtain ⟨c2, s2⟩ := L.fn.double (2 * e + 2 * f * x) (e + f * x) (by ring)
  have sq := L.fn.sq (e + f * x)
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have n1 := mul_ne_zero (mul_ne_zero h2 ha) hd
  have n2 := mul_ne_zero h2 ha
  have n3 := mul_ne_zero h2 hb
  refine ⟨by tauto, ⟨by tauto, fun _ => FunctionHasDerivativeAt.ln lc hF.1 rfl⟩, ?_⟩
  rw [c2, s2]
  rw [L.fn.tan_eq] at hv ⊢
  generalize I.sin (e + f * x) = S at *
  generalize I.cos (e + f * x) = C at *
  generalize c + d * x = U at *
  have hw : a * C + b * S ≠ 0 := fun h => hv (by field_simp; linear_combination h)
  have e1 : a + b * (S * C⁻¹) = (a * C + b * S) * C⁻¹ := by field_simp
  rw [e1, mul_inv U, mul_inv (a * C + b * S), inv_inv]
  have i1 : 2 * a * (2 * a)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero h2 ha)
  have i2 : 2 * b * (2 * b)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero h2 hb)
  have i3 : (2 * a)⁻¹ * b + (2 * b)⁻¹ * a = 0 := by
    field_simp
    linear_combination hab
  have i4 : d * (2 * a * d)⁻¹ = (2 * a)⁻¹ := by field_simp
  have key : (2 * a)⁻¹ + (2 * a)⁻¹ * (1 - 2 * S ^ 2) + (2 * b)⁻¹ * (2 * S * C) =
      C * (a * C + b * S)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hw]
    generalize (2 * a)⁻¹ = A at *
    generalize (2 * b)⁻¹ = B at *
    linear_combination (C - 2 * A * (a * C + b * S)) * sq + C ^ 3 * i1 + S ^ 2 * C * i2 +
      2 * S * C ^ 2 * i3
  generalize (a * C + b * S)⁻¹ = W at *
  linear_combination U⁻¹ * key + U⁻¹ * i4

/-- Over ℝ, a² + b² = 0 gives a = b = 0, and then the integrand divides by 0. -/
theorem rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts_no_real_instance : rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := conditionSumOfSquaresIsZero_iff.1 (hc (conditionSumOfSquaresIsZero "a" "b") (List.mem_of_getElem? (i := 0) rfl))
  simp only [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts, rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real,
    ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, h1, h2] at hv

theorem rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts.heads rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env hc t hF he =>
      ReductionHoldsForAllExponents.hasDerivAt_of_added_zero_term (rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)) hc hF (he.mono fun v hv => by
        exact ⟨by simp [DefinedWithPowers], hv _ (by simp [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionAwayFromBranchCuts])⟩)

end

end OSR.Rubi
