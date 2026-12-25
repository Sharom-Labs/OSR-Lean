module

public import OSR.Rubi.Chapter04.Section04_03_12.StatedRules001To010
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! Variants of rules in section 4.3.12 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction` with a change: only points x are taken where sin(a + b x + c x²) is not a real
number ≤ 0 (`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut
of ln(sin(a + b x + c x²)), although the integrand is differentiable there. -/
def rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts : CalculusRule := {rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction with
  id := rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction.id ++ "AwayFromBranchCuts"
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)]
  offCutComplex := [(.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))]}

/-- The heads `rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts.conditions
      (.app2 .add (.app2 .mul (.int 0) (.app1 .ln (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))) rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts.body)
      rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts.result rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts, rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  refine ⟨H6, ⟨⟨⟨H5, mul_ne_zero (by norm_num) (H4)⟩, mul_ne_zero (by norm_num) (H4)⟩, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(e * (b + 2 * c * x))) / (2 * c)) (L.fn.cot_eq (a + b * x + c * x ^ 2)) ?_
  have hx1 : I.sin (a + b * x + c * x ^ 2) ≠ 0 := (lc.ln_ne _ H5)
  generalize I.sin (a + b * x + c * x ^ 2) = X1 at *
  generalize I.ln X1 = X2 at *
  generalize I.fn .cot (a + b * x + c * x ^ 2) = X3 at *
  generalize I.cos (a + b * x + c * x ^ 2) = X4 at *
  field_simp
  ring

theorem rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts.heads rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts.heads])
    (fun E _ => by
      change BranchCutsAreThin _ _ "x" rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts.conditions rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts.body _
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t _ e he => ?_
      have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts])
      obtain rfl := List.mem_singleton.1 he
      exact ⟨.of_forall fun v => ⟨⟨trivial, trivial, trivial⟩, trivial, definedWithPowers_sq _ trivial⟩,
        (hasNonzeroDerivativeNear_sin_quadratic (a := env "a") (b := env "b") hc).congr fun v => by
          simp [evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two]; rfl⟩)
    fun E _ env hc t hF he => by
      have h1 := ReductionHoldsForAllExponents.hasDerivAt_of_added_zero_term (rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)) hc hF (he.mono fun v hv => by
        exact ⟨⟨⟨trivial, trivial, trivial⟩, trivial, definedWithPowers_sq _ trivial⟩,
          hv _ (List.mem_singleton.2 rfl)⟩)
      exact h1

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem exists_sin_quadratic_eq_one (a b c : ℝ) (hc : c ≠ 0) :
    ∃ t : ℝ, Real.sin (a + b * t + c * t ^ 2) = 1 := by
  set u := a - b ^ 2 / (4 * c) with hu
  have hp : 0 < 2 * Real.pi := by positivity
  have hy : ∃ k : ℤ, 0 ≤ (Real.pi / 2 + k * (2 * Real.pi) - u) / c := by
    rcases lt_or_gt_of_ne hc with hn | hn
    · obtain ⟨k, hk⟩ := exists_int_lt ((u - Real.pi / 2) / (2 * Real.pi))
      have := (lt_div_iff₀ hp).1 hk
      refine ⟨k, ?_⟩
      rw [div_eq_mul_inv]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (inv_nonpos.2 hn.le)
    · obtain ⟨k, hk⟩ := exists_int_gt ((u - Real.pi / 2) / (2 * Real.pi))
      have := (div_lt_iff₀ hp).1 hk
      exact ⟨k, div_nonneg (by linarith) hn.le⟩
  obtain ⟨k, hk⟩ := hy
  set y := Real.pi / 2 + (k : ℝ) * (2 * Real.pi) with hy
  set z := √((y - u) / c) with hz
  have hz2 := Real.sq_sqrt hk
  change z ^ 2 = (y - u) / c at hz2
  refine ⟨z - b / (2 * c), ?_⟩
  have hphase : a + b * (z - b / (2 * c)) + c * (z - b / (2 * c)) ^ 2 = y := by
    rw [show a + b * (z - b / (2 * c)) + c * (z - b / (2 * c)) ^ 2 = u + c * z ^ 2 by
      rw [hu]; field_simp; ring, hz2]
    field_simp
    ring
  rw [hphase, hy, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]

/-- The real restriction of the printed reduction to the logarithm's domain. -/
def rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument : CalculusRule := { rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts with
  id := "integration.rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument"
  offCutReal := rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts.offCutComplex
  offCutComplex := []
  description := "RUBI 4.3.12 #6, with positive real logarithm argument" }

/-- This reduction uses no extra heads. -/
def rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument.heads : List HeadSemantics := []

set_option maxHeartbeats 400000 in
private theorem rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument_cut (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      "x" rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument.conditions rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument.body rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument.offCutReal := by
  intro env hcs _
  have L := InterpretationLaws.realWithHeads E
  have K := PowerDerivativeLaws.realWithHeads E
  have h := L.allConditionsHold_of_conditions hcs
  simp only [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument] at h
  slope_values [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts] at h
  obtain ⟨t, ht⟩ := exists_sin_quadratic_eq_one (env "a") (env "b") (env "c") h.2.2.2
  have hp : ∀ᶠ w in 𝓝 t, 0 < Real.sin (env "a" + env "b" * w + env "c" * w ^ 2) := by
    apply continuousAt_const.eventually_lt (by fun_prop)
    rw [ht]; exact zero_lt_one
  refine ⟨t, hp.mono fun w hw => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument, rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts, rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction]
    simp [DefinedWithPowers, evalWithPowers, K.pow_two, Function.update_of_ne, Function.update_self]
    exact hw.ne'
  · intro q hq
    obtain rfl := List.mem_singleton.1 hq
    simp [DefinedWithPowers, evalWithPowers, K.pow_two, Function.update_of_ne, Function.update_self]
    exact hw

set_option maxHeartbeats 400000 in
/-- Instance: `a = π/2`, `b = c = d = e = 1`, near `x = 0`. -/
theorem rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument.heads rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument.heads], fun E _ => ⟨rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument_cut E, ?_⟩⟩
  change ReductionHoldsForAllExponents _ _ "x" rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument.conditions
    (undefinedOnBranchCutsOf rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument.body rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument.offCutReal) rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument.result rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionPositiveLogarithmArgument.integrals
  intro env hc t hF
  have H := rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
  obtain ⟨hI, hD⟩ := H env hc t (hF.mono fun w hw => by
    obtain ⟨hbody, hcut⟩ := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hw
    exact ⟨⟨trivial, ⟨⟨⟨trivial, trivial, trivial⟩, trivial, definedWithPowers_sq _ trivial⟩,
      (hcut _ (List.mem_singleton.2 rfl)).2⟩⟩, hbody⟩)
  refine ⟨hI, fun Φ hΦ => ?_⟩
  obtain ⟨hh, hder⟩ := hD Φ hΦ
  refine ⟨hh, hder.congr_deriv ?_⟩
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  rw [evalWithPowers_add, evalWithPowers_mul, evalWithPowers_int, Int.cast_zero, zero_mul, zero_add]
  rfl

end

end OSR.Rubi
