module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 4.1.2.1 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy` with a change: the zeros of a² - b² sin²(e + f x) are left out (`excluded`).
Without it: the integrand has a finite value at the zeros of a² - b² sin²(e + f x), but the result
or a new integrand divides by 0 there. -/
def rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero : CalculusRule := {rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy with
  id := rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy.id ++ "WhereDenominatorNonzero"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.var "n") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
  excluded := [(.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))]}

/-- The heads `rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero` uses, with their registered meanings. -/
def rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero.heads : List HeadSemantics := []

theorem rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int (-1)))) rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero.body)
      rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero.result rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero, rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (d * I.sin (e + f * x)) n * (d * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H8, H7⟩, hp1.1, H7⟩, H2, ?_⟩
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize eD1 : a ^ 2 + -1 * b ^ 2 * X1 ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero.conditions rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero.body [(.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))] := by
  intro env hc t _ e' he'
  obtain rfl := List.mem_singleton.1 he'
  have hb : env "b" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero, rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy])
  have hf : env "f" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero, rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy])
  filter_upwards [L.fn.eventually_add_mul_sin_linear_ne_zero (env "a") (env "e") hb hf t,
    L.fn.eventually_add_mul_sin_linear_ne_zero (env "a") (env "e") (neg_ne_zero.2 hb) hf t] with v h1 h2
  have hv : env "a" ^ 2 + -1 * env "b" ^ 2 * I.sin (env "e" + env "f" * v) ^ 2 ≠ 0 := fun h =>
    mul_ne_zero h1 h2 (by linear_combination h)
  exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by simp [TermIsDefined]), by
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simpa [exprValue] using hv⟩

theorem rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero.heads rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero.heads], fun E _ => ⟨rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero_excluded_points_isolated (InterpretationLaws.realWithHeads E),
    ((rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero.heads rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero.heads], fun E _ => ⟨rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero_excluded_points_isolated (InterpretationLaws.complexWithHeads E),
    ((rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyWhereDenominatorNonzero_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end

end OSR.Rubi
