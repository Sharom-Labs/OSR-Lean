module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_03.StatedRules001To014
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.FactorReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 4.1.0.3 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting` with a change: only points x are taken where neither a cos(e + f x) nor b sin(e + f x)
is a real number ≤ 0 (`offCutComplex`). Without it: over ℂ the printed result is not continuous
across the cut of the square roots of a cos(e + f x) and b sin(e + f x), although the integrand is
differentiable there. -/
def rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts : CalculusRule := {rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting with
  id := rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "f") (.int 0), .ne (.var "m") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]}

/-- The heads `rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts.conditions
      (.app2 .add (.app2 .mul (.int 0) (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int (-1)))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))) rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts.body)
      rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts.result rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts)) rfl (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts, rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, ⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := a * (I.cos (e + f * x))⁻¹) (e := m + -1 * 1) (r := P.pow (a * (I.cos (e + f * x))⁻¹) m * (a * (I.cos (e + f * x))⁻¹)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := b * (I.sin (e + f * x))⁻¹) (e := n + 1) (r := P.pow (b * (I.sin (e + f * x))⁻¹) n * (b * (I.sin (e + f * x))⁻¹)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a * I.cos (e + f * x)) (e := m + -1 * 1) (r := P.pow (a * I.cos (e + f * x)) (m + -1)) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a * (I.cos (e + f * x))⁻¹) (e := m + -1 * 1 + -1) (r := P.pow (a * (I.cos (e + f * x))⁻¹) m * ((a * (I.cos (e + f * x))⁻¹) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := b * (I.sin (e + f * x))⁻¹) (e := n + 1 + -1) (r := P.pow (b * (I.sin (e + f * x))⁻¹) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := a * I.cos (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow (a * I.cos (e + f * x)) (m + -1) * (a * I.cos (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp7 := L.shift (v := b * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (b * I.sin (e + f * x)) (n + 1) * (b * I.sin (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp8 := L.shift (v := a * I.cos (e + f * x)) (e := -1 * m) (r := (P.pow (a * I.cos (e + f * x)) (m + -1))⁻¹ * (a * I.cos (e + f * x))⁻¹) (-1) (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp9 := L.shift (v := b * I.sin (e + f * x)) (e := -1 * n) (r := (P.pow (b * I.sin (e + f * x)) (n + 1))⁻¹ * (b * I.sin (e + f * x))) (-1) 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, and_true]
  refine ⟨⟨hp8.1, hp9.1⟩, ⟨⟨⟨⟨⟨pow_ne_zero _ (H4), H8, hp1.1⟩, H10, hp2.1⟩, hp3.1⟩, H7⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H8 rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H10 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (a * I.cos (e + f * x)) (m + -1) ≠ 0 := (L.pow_ne H6)
  have hx2 : P.pow (b * I.sin (e + f * x)) (n + 1) ≠ 0 := (L.pow_ne H7)
  have hx3 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H8)
  have hx4 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H10)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (a * X1⁻¹) m = X3 at *
  generalize P.pow (b * X2⁻¹) n = X4 at *
  generalize P.pow (a * X1) (m + -1) = X5 at *
  generalize P.pow (b * X2) (n + 1) = X6 at *
  field_simp
  ring

theorem rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts.heads rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts.heads])
    (fun E _ => by
      change BranchCutsAreThin _ _ "x" rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts.conditions rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts.body _
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t _ e he => ?_
      have ha := ne_zero_of_conditionHoldsWithPowers hcs "a" (by simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts])
      have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts])
      have hf := ne_zero_of_conditionHoldsWithPowers hcs "f" (by simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts])
      rcases List.mem_pair.1 he with rfl | rfl
      · exact ⟨.of_forall fun v => by simp [DefinedWithPowers],
          (hasNonzeroDerivativeNear_mul_cos (e := env "e") ha hf).congr fun v => by simp [evalWithPowers]; exact .inl rfl⟩
      · exact ⟨.of_forall fun v => by simp [DefinedWithPowers],
          (hasNonzeroDerivativeNear_mul_sin (e := env "e") hb hf).congr fun v => by simp [evalWithPowers]; exact .inl rfl⟩)
    fun E _ env hc t hF he => by
      have h1 := ReductionHoldsForAllExponents.hasDerivAt_of_added_zero_term (rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts_holds_of_laws (.complex_away_from_log_cut E)) hc hF (he.mono fun v hv => by
        exact ⟨⟨by simp [DefinedWithPowers], by simp [DefinedWithPowers], .inr (.inl (hv _ (by simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts])))⟩,
          by simp [DefinedWithPowers], by simp [DefinedWithPowers], .inr (.inl (hv _ (by simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingAwayFromBranchCuts])))⟩)
      exact h1

end

end OSR.Rubi
