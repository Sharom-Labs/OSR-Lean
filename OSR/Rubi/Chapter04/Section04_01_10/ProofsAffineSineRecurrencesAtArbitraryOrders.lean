module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules001To037
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules009To032
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep the domain of the displayed formula without the order selectors. -/
def rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders : CalculusRule := { rubi04_01_10Rule018LinearPowerTimesSinPowerReduction with
  id := "integration.rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:18"
  conditions := [.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)] }

theorem rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders.conditions rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders.body rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders.result rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders, rubi04_01_10Rule018LinearPowerTimesSinPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "n" = n at *
  have hn2 := hc
  obtain ⟨H3, H4⟩ := hF
  have hp2 := L.shift (v := c + d * x) (e := m + 1) (r := P.pow (c + d * x) m *
      (c + d * x)) 1 1 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * x) (e := m + 1 + -1) (r := P.pow (c + d * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hs := L.shift (v := I.sin (e + f * x)) (e := n + -1)
    (r := P.pow (I.sin (e + f * x)) n * (I.sin (e + f * x))⁻¹) 1 (-1) H4 rfl
    (by push_cast; ring) (by simp)
  rw [neg_mul, one_mul]
  simp only [hp2.2, hp3.2, hs.2, and_true]
  have hn1 := right_ne_zero_of_mul hn2
  have hd := left_ne_zero_of_mul hn2
  refine ⟨⟨hp2.1, hs.1⟩, ⟨⟨⟨hp2.1, H4⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * x) m = X2 at *
  generalize P.pow X1 n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders_holds_real : rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders.HoldsForAllExponents .real := rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders_holds_of_laws InterpretationLaws.real

theorem rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders_holds_complex : rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders_instance_real :
    let r := rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "a" then 2 else if s ∈ (["b", "c", "d", "f", "e"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  norm_num [rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders, rubi04_01_10Rule018LinearPowerTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, hs, K.pow_two]

theorem rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders_instance_complex :
    let r := rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "a" then 2 else if s ∈ (["b", "c", "d", "f", "e"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin]
    exact Complex.ofReal_mem_slitPlane.2 hs
  norm_num [rubi04_01_10Rule018LinearPowerTimesSinPowerReductionForArbitraryOrders, rubi04_01_10Rule018LinearPowerTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.one_mem_slitPlane, Complex.ofReal_mem_slitPlane, hc, K.pow_two]

/-- Keep the domain of the displayed formula without the order selectors. -/
def rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders : CalculusRule := { rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy with
  id := "integration.rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:29"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders.conditions rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders.body
        rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders.result rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders, rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e,
      env "f" = f at *
  obtain ⟨H1, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hm := L.shift (v := c + d * x) (e := m + -1)
    (r := P.pow (c + d * x) m * (c + d * x)⁻¹) 1 (-1) H6 rfl
    (by push_cast; ring) (by simp)
  rw [neg_mul, one_mul]
  simp only [hm.2, and_true]
  have hn1 : a + b * I.sin (e + f * x) ≠ 0 := fun h => H7 (by
      linear_combination (a + b * I.sin (e + f * x)) * h)
  have hn2 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨H6, hn2⟩, hm.1, hn2⟩, ⟨⟨⟨H6, mul_ne_zero (mul_ne_zero (H5) (H1)) (hn2)⟩, H1⟩,
      mul_ne_zero (H5) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * x) m * b ^ 2)) / ((a - b) * (a + b) * (a + b * I.sin
      (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn4 : a - b ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn6 : a + b ≠ 0 := fun h => hn5 (by linear_combination h)
  generalize P.pow (c + d * x) m = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize I.cos (e + f * x) = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : a ^ 2 + -1 * b ^ 2 = D2 at *
  generalize eD3 : a + b * X2 = D3 at *
  generalize eD4 : a - b = D4 at *
  generalize eD5 : a + b = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders_holds_real : rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders.HoldsForAllExponents .real :=
    rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders_holds_of_laws InterpretationLaws.real

theorem rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders_holds_complex : rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders_instance_real :
    let r := rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "a" then 2 else if s ∈ (["b", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders, rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two, K.pow_two]

theorem rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders_instance_complex :
    let r := rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "a" then 2 else if s ∈ (["b", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionForArbitraryOrders, rubi04_01_10Rule033LinearPowerOverSquareOfLinearInSinReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.one_mem_slitPlane, Complex.ofReal_mem_slitPlane, K.pow_two]

/-- Keep the domain of the displayed formula without the order selectors. -/
def rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders : CalculusRule := { rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReduction with
  id := "integration.rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:30"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders.conditions rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders.body rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders.result rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders, rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨H1, H5, hn1⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hm := L.shift (v := c + d * x) (e := m + -1)
    (r := P.pow (c + d * x) m * (c + d * x)⁻¹) 1 (-1) H6 rfl
    (by push_cast; ring) (by simp)
  have hp := L.shift (v := a + b * I.sin (e + f * x)) (e := n + 1)
    (r := P.pow (a + b * I.sin (e + f * x)) n * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
    (by push_cast; ring) (by simp)
  have he := L.shift (v := a + b * I.sin (e + f * x)) (e := n + 1 + -1)
    (r := P.pow (a + b * I.sin (e + f * x)) n) 1 0 H7 rfl
    (by push_cast; ring) (by simp)
  rw [neg_mul, one_mul]
  simp only [hm.2, hp.2, he.2, and_true]
  have hn2 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn4 : f * (n + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show f * (n + 1) * (a ^ 2 + -1 * b ^ 2) = (n + 1) * f * (a - b) * (a + b) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H5)) (hn2)) (hn3)
  have hn5 : (n + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show (n + 1) * (a ^ 2 + -1 * b ^ 2) = (n + 1) * (a - b) * (a + b) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) (hn3)
  refine ⟨⟨⟨H6, hp.1⟩, ⟨hm.1, hp.1⟩, H6, hp.1⟩, ⟨⟨⟨⟨⟨H6, hp.1⟩, hn4⟩, H1⟩, hn4⟩, hn5⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) n * P.pow (c + d * x) m * b ^ 2)) / ((a - b) * (a + b))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn6 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : a - b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn8 : a + b ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * x) m = X2 at *
  generalize P.pow (a + b * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : a ^ 2 + -1 * b ^ 2 = D3 at *
  generalize eD4 : a - b = D4 at *
  generalize eD5 : a + b = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders_holds_real : rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders.HoldsForAllExponents .real := rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders_holds_of_laws InterpretationLaws.real

theorem rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders_holds_complex : rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders_instance_real :
    let r := rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "a" then 2 else if s ∈ (["b", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders, rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, K.pow_two, K.pow_two]

theorem rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders_instance_complex :
    let r := rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "a" then 2 else if s ∈ (["b", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReductionForArbitraryOrders, rubi04_01_10Rule034LinearPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.one_mem_slitPlane, Complex.ofReal_mem_slitPlane, K.pow_two]

end OSR.Rubi
