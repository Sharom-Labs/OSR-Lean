module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules002To046
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.CosecantReduction
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! Cosecant recurrences for affine powers, on the domain of the written result. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #4: retain the written domain without the recurrence-selection tests. -/
def rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction with
  id := "integration.rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int (-1))) (.int 0)] }

def rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.heads : List HeadSemantics := rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads

theorem rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.body)
      rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.result rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors, rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, hq2, ha0, H3, hn1⟩ := hc
  have H2 : b ≠ 0 := by
    intro hb
    exact ha0 (by simpa [hb] using hq2)
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1 * 1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1 * 1 + -1) (r :=
      P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * ((-(a * d) / b + d * I.fn .csc
      (e + f * x)) ^ 2)⁻¹) 1 (-2) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 2 * n - 1 ≠ 0 := by simpa [sub_eq_add_neg] using hn1
  have hn2 : f * (2 * n + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (2 * n - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero H10 H8))) (hn1)
  refine ⟨⟨⟨H11, H10⟩, H11, hp1.1⟩, ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H11, hp1.1⟩, ⟨H11, H10⟩,
      hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl, fun _ => H8⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a ^ 2 *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n + a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n + b ^ 2 * I.fn .csc
      (e + f * x) ^ 2))) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n - 1) *
      (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2)) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H7)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * b * I.fn .csc
      (e + f * x)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (a - b * I.fn .csc
      (e + f * x)))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * I.fn .csc
      (e + f * x) ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n + a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n + b ^ 2 * I.fn .csc
      (e + f * x) ^ 2))) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n - 1) *
      (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 H8)
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : 2 * n + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show 2 * n - 1 = 2 * n + -1 * 1 by ring]
  have hn4 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + -1 * 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.heads rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.heads, rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.heads rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.heads, rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

/-- #5: retain the written domain without the recurrence-selection tests. -/
def rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors : CalculusRule := { rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction with
  id := "integration.rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1)) (.int 0)] }

def rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.heads : List HeadSemantics := rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads

theorem rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.body)
      rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.result rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors, rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, hq2, ha0, H3, hn1⟩ := hc
  have H2 : b ≠ 0 := by
    intro hb
    exact ha0 (by simpa [hb] using hq2)
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11, H12⟩ := hF
  have H4 : -(a * d) / b ≠ 0 := by
    intro h
    have ha : a ≠ 0 := by
      intro h0
      exact H2 (by simpa [h0] using hq2)
    have hd : d = 0 := (mul_eq_zero.mp (neg_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right H2))).resolve_left ha
    exact L.pow.ne_zero _ _ H12 (by simp [hd])
  have hp1 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero H10 H8))) (hn1)
  refine ⟨⟨⟨H11, H10⟩, H11, hp2.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H11, H12⟩, ⟨H11, H10⟩,
      hn2⟩, H4⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl, fun _ => H8⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H7)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * b * I.fn .csc
      (e + f * x))) / (a * I.root (a + b * I.fn .csc (e + f * x)) 2)) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * I.fn .csc
      (e + f * x) ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (a * I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) hq2 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 H8)
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn4 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  have ha : a ≠ 0 := by
    intro h
    have hb : b = 0 := by simpa [h] using hq2
    exact H2 hb
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.heads rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.heads, rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.heads rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors.heads, rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))⟩,
    ((rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end OSR.Rubi
