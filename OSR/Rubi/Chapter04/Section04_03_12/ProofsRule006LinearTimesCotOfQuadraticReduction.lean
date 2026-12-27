module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_12.StatedRules001To010
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.BranchCutResult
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

theorem rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts.heads rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAwayFromBranchCuts.heads])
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

/-- Use the real logarithm of the absolute value of the sine. -/
def rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAbsoluteValueForm : CalculusRule := { rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction with
  id := "integration.rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAbsoluteValueForm"
  result := (Expr.app2 .add (Expr.app2 .mul (Expr.app2 .mul (Expr.var "e") (.app1 .ln (.app1 .abs (.app1 .sin (Expr.app2 .add (Expr.app2 .add (Expr.var "a") (Expr.app2 .mul (Expr.var "b") (Expr.var "x"))) (Expr.app2 .mul (Expr.var
    "c") (Expr.pow (Expr.var "x") (Expr.int 2)))))))) (Expr.pow (Expr.app2 .mul (Expr.int 2) (Expr.var "c")) (Expr.int (-1)))) (Expr.app2 .mul (Expr.app2 .mul (Expr.app2 .add (Expr.app2 .mul (Expr.app2 .mul (Expr.int 2) (Expr.var "c"))
    (Expr.var "d")) (Expr.app2 .mul (Expr.app2 .mul (Expr.int (-1)) (Expr.var "b")) (Expr.var "e"))) (Expr.pow (Expr.app2 .mul (Expr.int 2) (Expr.var "c")) (Expr.int (-1)))) (Expr.var "osrIntegral1")))
  description := "RUBI 4.3.12 #6, with the logarithm of an absolute value" }

/-- This reduction uses no extra heads. -/
def rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAbsoluteValueForm.heads : List HeadSemantics := []

set_option maxHeartbeats 400000 in
/-- Instance: `a = −π/2`, `b = c = d = e = 1`, near `x = 0`. -/
theorem rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAbsoluteValueForm.heads rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAbsoluteValueForm.heads], fun E _ => ?_⟩
  change ReductionHoldsForAllExponents _ _ "x" rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAbsoluteValueForm.conditions rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAbsoluteValueForm.body rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAbsoluteValueForm.result rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAbsoluteValueForm.integrals
  intro env hc t hF
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionAbsoluteValueForm, rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction, Toolkit.productExpression, Toolkit.sumExpression, Toolkit.variableExpression, Toolkit.integerExpression,
    Toolkit.powerExpression, assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, ConditionHoldsWithPowers, K.pow_two, K.pow_neg_one] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hcoeff, _, _, hc0⟩ := hc
  have L := InterpretationLaws.realWithHeads E
  have hsin : ∀ᶠ w in 𝓝 t, Real.sin (a + b * w + c * w ^ 2) ≠ 0 := hF.mono fun w hw =>
    L.fn.cot_ne _ hw
  refine ⟨hF, fun Φ hΦ => ?_⟩
  set u : ℝ → ℝ := fun x => a + b * x + c * x ^ 2 with hu
  have hu' : HasDerivAt u (b + 2 * c * t) t := by
    change HasDerivAt (fun x : ℝ => a + b * x + c * x ^ 2) (b + 2 * c * t) t
    convert (((hasDerivAt_id' t).const_mul b).const_add a).add (((hasDerivAt_id' t).pow 2).const_mul c) using 1
    ring
  have hlog := ((Real.hasDerivAt_log hsin.self_of_nhds).comp t ((Real.hasDerivAt_sin (u t)).comp t hu'))
  have hlog' : HasDerivAt (fun x => Real.log |Real.sin (u x)|) _ t :=
    hlog.congr_of_eventuallyEq (.of_forall fun _ => Real.log_abs _)
  have H := ((hlog'.const_mul e).mul_const (2 * c)⁻¹).add
    (hΦ.const_mul ((2 * c * d + -1 * b * e) * (2 * c)⁻¹))
  refine ⟨?_, ?_⟩
  · exact ⟨⟨.of_forall fun _ => trivial, hsin.mono fun _ hw => abs_pos.2 hw⟩, Or.inl hc0⟩
  · have hder := H.congr_deriv (show _ = (d + e * t) * (FieldInterpretation.real.withHeadInterpretation E).fn .cot (u t) by
      rw [L.fn.cot_eq]
      change e * ((Real.sin (u t))⁻¹ * (Real.cos (u t) * (b + 2 * c * t))) * (2 * c)⁻¹ +
        (2 * c * d + -1 * b * e) * (2 * c)⁻¹ * (Real.cos (u t) * (Real.sin (u t))⁻¹) =
        (d + e * t) * (Real.cos (u t) * (Real.sin (u t))⁻¹)
      generalize Real.cos (u t) = C
      generalize (Real.sin (u t))⁻¹ = S
      field_simp
      ring)
    change HasDerivAt (fun w => e * Real.log |Real.sin (u w)| * (c⁻¹ * 2⁻¹) +
        (2 * c * d + -(b * e)) * (c⁻¹ * 2⁻¹) * Φ "osrIntegral1" w) _ t
    convert hder using 1
    funext w
    simp only [Pi.add_apply, mul_inv]
    ring

end

end OSR.Rubi
