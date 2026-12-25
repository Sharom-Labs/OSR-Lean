module

public import OSR.Rubi.Chapter04.Section04_03_12.StatedRules001To010
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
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

end OSR.Rubi
