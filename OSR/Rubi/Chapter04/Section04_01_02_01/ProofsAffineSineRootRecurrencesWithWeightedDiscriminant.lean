module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Affine sine square-root recurrences with weighted discriminants -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written square-root recurrence without order selection tests. -/
def rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction with
  id := "integration.rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1)) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.int 2) (.var "n"))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "c"))))) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))))) (.int 0)] }

/-- This recurrence uses no open heads. -/
noncomputable def rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.body)
      rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨H4, H5, hn1, hq0, hqS⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (c + d * I.sin (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow
      (c + d * I.sin (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : f * (2 * n + 1) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + 1) * I.root (a + b * I.sin (e + f * x)) 2 = f * I.root
        (a + b * I.sin (e + f * x)) 2 * ((2 * n) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) ((L.root_ne_zero H8 H7))) (hn1)
  have hn3 : b * (2 * n + 1) ≠ 0 := by
    rw [show b * (2 * n + 1) = b * ((2 * n) + 1) by ring]
    exact mul_ne_zero (H4) (hn1)
  refine ⟨⟨H8, hp2.1⟩, ⟨⟨⟨H9, H8, hn2⟩, hn3⟩, fun _ => H7⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) n * b * (a * d *
      (2 * n) - b * c + b * d * I.sin (e + f * x) * (2 * n) - b * d * I.sin (e + f * x)))) /
      (I.root (a + b * I.sin (e + f * x)) 2 * ((2 * n) + 1) * (a + b * I.sin (e + f * x)) *
      (c + d * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.sin (e + f * x)) n * (a * d *
      (2 * n) - b * c - b * d * I.sin (e + f * x) * (2 * n) - b * d * I.sin (e + f * x))) /
      (b * I.root (a + b * I.sin (e + f * x)) 2 * ((2 * n) + 1) * (c + d * I.sin
      (e + f * x)))) hs1 ?_
  have hweighted : (a ^ 2 + -b ^ 2) * ((a * d * (2 * n) - b * c) + (b * d * (2 * n - 1)) * I.sin (e + f * x)) = 0 := by
    linear_combination hq0 + I.sin (e + f * x) * hqS
  refine eq_of_eq_add_mul_sub (P.pow (c + d * I.sin (e + f * x)) n / (b * (I.root (a + b * I.sin (e + f * x)) 2) * (2 * n + 1) * (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)))) hweighted ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 H7)
  have hx2 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : 2 * n + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.heads rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))⟩,
    ((rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.heads rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))⟩,
    ((rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

/-- The written square-root recurrence without order selection tests. -/
def rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction with
  id := "integration.rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 3))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "c"))))) (.int 0),
    .eq (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 2)))) (.int 0)] }

/-- This recurrence uses no open heads. -/
noncomputable def rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.body)
      rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨H5, H6, hn6, H2, hq0, hqS⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (c + d * I.sin (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow
      (c + d * I.sin (e + f * x)) n) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 2 * n + 2 ≠ 0 := fun h => hn6 (by linear_combination h / 2)
  have hn2 : c - d ≠ 0 := fun h => H2 (by linear_combination (c + d) * h)
  have hn3 : c + d ≠ 0 := fun h => H2 (by linear_combination (c - d) * h)
  have hn4 : f * (n + 1) * (c ^ 2 + -1 * d ^ 2) * I.root (a + b * I.sin
      (e + f * x)) 2 ≠ 0 := by
    rw [show f * (n + 1) * (c ^ 2 + -1 * d ^ 2) * I.root (a + b * I.sin (e + f * x)) 2 =
        (1 / 2) * ((2 * n) + 2) * f * I.root (a + b * I.sin (e + f * x)) 2 * (c - d) * (c + d) by
        (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H6)) ((L.root_ne_zero H9 H8))) (hn2)) (hn3)
  have hn5 : 2 * b * (n + 1) * (c ^ 2 + -1 * d ^ 2) ≠ 0 := by
    rw [show 2 * b * (n + 1) * (c ^ 2 + -1 * d ^ 2) = ((2 * n) + 2) * b * (c - d) *
        (c + d) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H5)) (hn2)) (hn3)
  refine ⟨⟨H9, hp1.1⟩, ⟨⟨⟨hp1.1, H9, hn4⟩, hn5⟩, fun _ => H8⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) n * (a * d - b * c) *
      (a * d * (2 * n) + 2 * a * d - b * c + b * d * I.sin (e + f * x) * (2 * n) + b * d * I.sin
      (e + f * x)))) / (I.root (a + b * I.sin (e + f * x)) 2 * ((2 * n) + 2) * (c - d) * (c + d) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H9
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) n * (a * c * d *
      (2 * n) + 3 * a * c * d + a * d ^ 2 * I.sin (e + f * x) * (2 * n) + 3 * a * d ^ 2 * I.sin
      (e + f * x) - b * c ^ 2 - b * c * d * I.sin (e + f * x) * (2 * n) - 3 * b * c * d * I.sin
      (e + f * x) - b * d ^ 2 * (2 * n) - 2 * b * d ^ 2))) / (b * I.root (a + b * I.sin
      (e + f * x)) 2 * ((2 * n) + 2) * (c - d) * (c + d))) hs1 ?_
  have hweighted : (a ^ 2 + -b ^ 2) * ((a * d * (2 * n + 3) - b * c) + (b * d * (2 * n + 2)) * I.sin (e + f * x)) = 0 := by
    linear_combination hq0 + I.sin (e + f * x) * hqS
  refine eq_of_eq_add_mul_sub (-(P.pow (c + d * I.sin (e + f * x)) n * (c + d * I.sin (e + f * x))) / (b * (I.root (a + b * I.sin (e + f * x)) 2) * (2 * n + 2) * (c - d) * (c + d) * (a + b * I.sin (e + f * x)))) hweighted ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 H8)
  rw [show (2 * n) + 2 = 2 * (n + 1) by ring]
  have hn7 : c - d ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn8 : c + d ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : c ^ 2 + -1 * d ^ 2 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : c - d = D4 at *
  generalize eD5 : c + d = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.heads rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))⟩,
    ((rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.heads rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))⟩,
    ((rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end OSR.Rubi
