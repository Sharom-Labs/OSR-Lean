module

public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules065To070WithPowersOfCscAndLinearInCsc
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules071To073OfSqrtOfLinearInCsc
public import OSR.Toolkit.CosecantReduction
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Cosecant recurrences with square roots and unrestricted powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem cscRadicandEventuallyNonzero {cs : List Condition} {F : Expr}
    (C : TrigAndExpLaws I)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) →
      (env "a" ≠ 0 ∨ env "b" ≠ 0) ∧ env "f" ≠ 0) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" cs F
      [.app2 .add (.var "a") (.app2 .mul (.var "b")
        (.app1 .csc (linearInXWithCoefficients "e" "f")))] := by
  intro env hc t _ e he
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨hab, hf⟩ := h env hc
  have hs := C.eventually_sin_linear_ne_zero (env "e") hf t
  have hsum : ∀ᶠ v in 𝓝[≠] t, env "b" + env "a" * I.sin (env "e" + env "f" * v) ≠ 0 := by
    by_cases ha : env "a" = 0
    · have hb : env "b" ≠ 0 := hab.resolve_left (fun h => h ha)
      simp [ha, hb]
    · exact C.eventually_add_mul_sin_linear_ne_zero (env "b") (env "e") ha hf t
  filter_upwards [hs, hsum] with v hv hq
  have hne := C.add_mul_csc_ne_zero_of_sin hv hq
  constructor
  · simpa [DefinedWithPowers, evalWithPowers, linearInXWithCoefficients] using C.csc_of _ hv
  · simpa [evalWithPowers, linearInXWithCoefficients] using hne

/-- The written recurrence away from zeros of the root in the remaining integral. -/
def rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction with
  id := "integration.rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions"
  conditions := [.or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0)),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int (-1))) (.int 0)]
  excluded := [.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (linearInXWithCoefficients "e" "f")))] }

/-- This recurrence uses no added heads. -/
noncomputable def rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.conditions (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (linearInXWithCoefficients "e" "f")))) (.int (-1)))) rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.body) rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.result rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions, rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReduction, linearInXWithCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨-, H4, hn⟩ := hc
  obtain ⟨⟨H6, hn5⟩, ⟨H6', H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 1 + -1) (r :=
      P.pow (d * I.fn .csc (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1
      (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1 * 2) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * ((d * I.fn .csc (e + f * x)) ^ 2)⁻¹) 1
      (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn7 : 2 * n - 1 ≠ 0 := fun h => hn (by linear_combination h)
  have hd : d ≠ 0 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H9)).1
  have hn8 : f * (2 * n + -1 * 1) ≠ 0 := by
    rw [show f * (2 * n + -1 * 1) = ((2 * n) - 1) * f by ring]
    exact mul_ne_zero (hn7) (H4)
  have hn9 : 2 * n + -1 * 1 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨⟨⟨H8, hp3.1⟩, H8, H8⟩, ⟨H8, H7⟩, (L.root_ne_zero H7 hn5)⟩, ⟨⟨⟨⟨⟨H8, H7⟩, H8, hp1.1⟩, hn8⟩,
      hn9⟩, ⟨fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl, fun _ => hn5⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) n * I.cos
      (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a *
      (2 * n) - 2 * a + b * I.fn .csc (e + f * x) * (2 * n) - b * I.fn .csc (e + f * x))) /
      (((2 * n) - 1) * I.fn .csc (e + f * x) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_csc
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (d * I.fn .csc (e + f * x)) n * I.root
      (a + b * I.fn .csc (e + f * x)) 2) / (((2 * n) - 1) * I.fn .csc (e + f * x))) (L.fn.sin_csc
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (d * I.fn .csc (e + f * x)) n * I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a * (2 * n) - 2 * a + b * I.fn .csc (e + f * x) *
      (2 * n) - b * I.fn .csc (e + f * x))) / (((2 * n) - 1) * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cos_sq_eq_one_sub_inv_csc_sq (e + f * x)) ?_
  have hs1 := L.root_sq _ H7
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) n * (a * I.fn .csc
      (e + f * x) ^ 2 + a * (2 * n) - 4 * a + b * I.fn .csc (e + f * x) *
      (2 * n) - 3 * b * I.fn .csc (e + f * x)))) / (((2 * n) - 1) * I.root (a + b * I.fn .csc
      (e + f * x)) 2 * I.fn .csc (e + f * x) ^ 2 * (a + b * I.fn .csc (e + f * x)))) hs1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H7 hn5)
  rw [show (2 * n) - 1 = 2 * n + -1 * 1 by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.sin (e + f * x) = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize I.fn .cot (e + f * x) = X6 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads], fun E _ => ⟨?_, ?_⟩⟩
  · apply cscRadicandEventuallyNonzero (TrigAndExpLaws.realWithHeads E)
    intro env hc
    have hab := hc _ (List.mem_of_getElem? (i := 0) rfl)
    have hf := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    exact ⟨by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hab, hf⟩
  · exact (rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _

theorem rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads], fun E _ => ⟨?_, ?_⟩⟩
  · apply cscRadicandEventuallyNonzero (TrigAndExpLaws.complexWithHeads E)
    intro env hc
    have hab := hc _ (List.mem_of_getElem? (i := 0) rfl)
    have hf := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    exact ⟨by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hab, hf⟩
  · exact (rubi04_05_01_02Rule070SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _

/-- The written recurrence away from zeros of the root in the remaining integral. -/
def rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions : CalculusRule := { rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction with
  id := "integration.rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions"
  conditions := [.or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0)),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)]
  excluded := [.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (linearInXWithCoefficients "e" "f")))] }

/-- This recurrence uses no added heads. -/
noncomputable def rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.conditions (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (linearInXWithCoefficients "e" "f")))) (.int (-1)))) rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.body) rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.result rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions, rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction, linearInXWithCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨-, H4, hn⟩ := hc
  obtain ⟨⟨H6, hn5⟩, ⟨H6', H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) n * (d * I.fn .csc (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn7 : 2 * n ≠ 0 := mul_ne_zero (by norm_num) hn
  have hd : d ≠ 0 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H9)).1
  have hn8 : f * n ≠ 0 := mul_ne_zero H4 hn
  have hn9 : 2 * d * n ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (hd)) hn
  refine ⟨⟨⟨⟨H8, hp2.1⟩, H8, H8⟩, ⟨H8, H7⟩, (L.root_ne_zero H7 hn5)⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _
      (L.fn.csc_ne _ H6)), H8, H7⟩, H8, H9⟩, hn8⟩, hn9⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _
      (L.fn.csc_ne _ H6)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl, fun _ => hn5⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) n * I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a * (2 * n) + 2 * a + b * I.fn .csc (e + f * x) *
      (2 * n) + 3 * b * I.fn .csc (e + f * x)))) / ((2 * n) * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  have hs1 := L.root_sq _ H7
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) n * I.fn .csc
      (e + f * x) * (a * I.fn .csc (e + f * x) * (2 * n) + 2 * a * I.fn .csc
      (e + f * x) + b * I.fn .csc (e + f * x) ^ 2 * (2 * n) + 3 * b * I.fn .csc
      (e + f * x) ^ 2 - b))) / ((2 * n) * I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) hs1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H7 hn5)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads], fun E _ => ⟨?_, ?_⟩⟩
  · apply cscRadicandEventuallyNonzero (TrigAndExpLaws.realWithHeads E)
    intro env hc
    have hab := hc _ (List.mem_of_getElem? (i := 0) rfl)
    have hf := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    exact ⟨by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hab, hf⟩
  · exact (rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _

theorem rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions.heads], fun E _ => ⟨?_, ?_⟩⟩
  · apply cscRadicandEventuallyNonzero (TrigAndExpLaws.complexWithHeads E)
    intro env hc
    have hab := hc _ (List.mem_of_getElem? (i := 0) rfl)
    have hf := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
    exact ⟨by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hab, hf⟩
  · exact (rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _

end OSR.Rubi
