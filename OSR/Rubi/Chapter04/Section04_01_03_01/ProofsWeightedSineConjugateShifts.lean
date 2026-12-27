module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Only the domain of the written recurrence and its algebraic relations are needed. -/
def rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReduction with
  id := "integration.rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0), .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0), .ne (.var "f") (.int 0)] }

private theorem rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.body rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.result rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors, rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨hq1, hq2, H1, H4⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have ha0 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0) |>.1 (by simpa [ha, neg_eq_zero] using hq2)
    exact (L.pow.ne_zero _ _ H10) (by simp [ha, hb])
  have hb0 : b ≠ 0 := by
    intro hb
    exact (pow_ne_zero 2 ha0) (by simpa [hb] using hq2)
  have hd0 : d ≠ 0 := by
    intro hd
    have hc0 : c = 0 := (mul_eq_zero.1 (by simpa [hd] using hq1 : b * c = 0)).resolve_left hb0
    exact (L.pow.ne_zero _ _ H11) (by simp [hc0, hd])
  obtain rfl : c = -(a * d) / b := (eq_div_iff hb0).2 (by linear_combination hq1)
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp3.1, H11⟩, ⟨⟨⟨H10, H11⟩, mul_ne_zero (mul_ne_zero (ha0) (H4)) (H1)⟩, mul_ne_zero
      (mul_ne_zero (ha0) (hb0)) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * b * (-(A * b) + B * a) * (a * m - a * n - b * m * I.sin
      (e + f * x) - b * n * I.sin (e + f * x)))) / (a * (2 * m + 1) * (a - b * I.sin (e + f * x)) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (-(A * b) + B * a) * (a * m - a * n - b * m * I.sin
      (e + f * x) - b * n * I.sin (e + f * x))) / (a * b * (2 * m + 1) * (a - b * I.sin
      (e + f * x)) * (a + b * I.sin (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp; ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : 2 * m + 1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule007TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Only the domain of the written recurrence and its algebraic relations are needed. -/
def rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReduction with
  id := "integration.rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.var "B") (.int 0), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0), .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0), .ne (.var "f") (.int 0)] }

private theorem rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.body rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.result rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors, rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨-, hq1, hq2, H1, H4⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have ha0 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0) |>.1 (by simpa [ha, neg_eq_zero] using hq2)
    exact (L.pow.ne_zero _ _ H10) (by simp [ha, hb])
  have hb0 : b ≠ 0 := by
    intro hb
    exact (pow_ne_zero 2 ha0) (by simpa [hb] using hq2)
  have hd0 : d ≠ 0 := by
    intro hd
    have hc0 : c = 0 := (mul_eq_zero.1 (by simpa [hd] using hq1 : b * c = 0)).resolve_left hb0
    exact (L.pow.ne_zero _ _ H11) (by simp [hc0, hd])
  obtain rfl : c = -(a * d) / b := (eq_div_iff hb0).2 (by linear_combination hq1)
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨H10, H11⟩, ⟨⟨⟨H10, H11⟩, mul_ne_zero (H4) (H1)⟩, mul_ne_zero (hd0) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * B * b * (a * m - a * n - b * m * I.sin (e + f * x) - b * n * I.sin
      (e + f * x)))) / ((m + n + 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin (e + f * x))))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * B * (a * m - a * n - b * m * I.sin (e + f * x) - b * n * I.sin
      (e + f * x))) / (b * (m + n + 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp; ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : m + n + 1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Only the domain of the written recurrence and its algebraic relations are needed. -/
def rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopy with
  id := "integration.rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors"
  conditions := [.ne (.var "B") (.int 0), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0), .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0), .ne (.var "f") (.int 0)] }

private theorem rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors.conditions rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors.body
        rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors.result rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors, rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨-, hq1, hq2, H1, H4⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have ha0 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0) |>.1 (by simpa [ha, neg_eq_zero] using hq2)
    exact (L.pow.ne_zero _ _ H10) (by simp [ha, hb])
  have hb0 : b ≠ 0 := by
    intro hb
    exact (pow_ne_zero 2 ha0) (by simpa [hb] using hq2)
  have hd0 : d ≠ 0 := by
    intro hd
    have hc0 : c = 0 := (mul_eq_zero.1 (by simpa [hd] using hq1 : b * c = 0)).resolve_left hb0
    exact (L.pow.ne_zero _ _ H11) (by simp [hc0, hd])
  obtain rfl : c = -(a * d) / b := (eq_div_iff hb0).2 (by linear_combination hq1)
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨H10, H11⟩, ⟨⟨⟨H10, H11⟩, mul_ne_zero (H4) (H1)⟩, mul_ne_zero (hd0) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * B * b * (a * m - a * n - b * m * I.sin (e + f * x) - b * n * I.sin
      (e + f * x)))) / ((m + n + 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin (e + f * x))))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * B * (a * m - a * n - b * m * I.sin (e + f * x) - b * n * I.sin
      (e + f * x))) / (b * (m + n + 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp; ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : m + n + 1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors_holds_real :
    rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors_holds_complex :
    rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule008TwoPowersOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Only the domain of the written recurrence and its algebraic relations are needed. -/
def rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction with
  id := "integration.rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0), .ne (.var "f") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

private theorem rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.body rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.result rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors, rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨hq1, hPlus, H5, H7, hn1⟩ := hc
  have hv1 : a * d + b * c ≠ 0 := fun h => hPlus (by linear_combination h)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1
      (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : d * f * (n + 1) * (b * c + a * d) ≠ 0 := by
    rw [show d * f * (n + 1) * (b * c + a * d) = (n + 1) * d * f * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H7)) (H5)) (hv1)
  have hn3 : d * (n + 1) * (b * c + a * d) ≠ 0 := by
    rw [show d * (n + 1) * (b * c + a * d) = (n + 1) * d * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H7)) (hv1)
  refine ⟨⟨hp1.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * b ^ 2 * (-(A * d) + B * c) * (2 * a * d * n + 2 * a * d + b * c *
      (2 * m) - 2 * b * c + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x) *
      (2 * m)))) / (2 * d * (n + 1) * (a + b * I.sin (e + f * x)) ^ 2 * (a * d + b * c)))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * (2 * A * a * d ^ 2 * n + 2 * A * a * d ^ 2 + A * b * c * d *
      (2 * m) - 2 * A * b * c * d + 2 * A * b * d ^ 2 * n * I.sin
      (e + f * x) + A * b * d ^ 2 * I.sin (e + f * x) * (2 * m) + 2 * B * a * d ^ 2 * n * I.sin
      (e + f * x) + 2 * B * a * d ^ 2 * I.sin (e + f * x) - B * b * c ^ 2 *
      (2 * m) + 2 * B * b * c ^ 2 - B * b * c * d * I.sin (e + f * x) *
      (2 * m) + 2 * B * b * c * d * I.sin (e + f * x) + 2 * B * b * d ^ 2 * n * I.sin
      (e + f * x) ^ 2 + 2 * B * b * d ^ 2 * I.sin (e + f * x) ^ 2))) / (2 * d * (n + 1) *
      (a + b * I.sin (e + f * x)) ^ 2 * (a * d + b * c))) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : b * c + a * d ≠ 0 := fun h => hv1 (by linear_combination h)
  rw [show a * d + b * c = b * c + a * d by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : b * c + a * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Only the domain of the written recurrence and its algebraic relations are needed. -/
def rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReduction with
  id := "integration.rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.var "B") (.int 0), .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)] }

private theorem rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.body rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.result rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors, rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨-, hq1, H5, H7, hmn⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * n + 2 * m + 2 ≠ 0 := fun h => hmn (by linear_combination (1 / 2) * h)
  have hn2 : d * f * (m + n + 1) ≠ 0 := by
    rw [show d * f * (m + n + 1) = (1 / 2) * d * f * (2 * n + (2 * m) + 2) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H5)) (hn1)
  have hn3 : d * (m + n + 1) ≠ 0 := by
    rw [show d * (m + n + 1) = (1 / 2) * d * (2 * n + (2 * m) + 2) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)
  refine ⟨⟨hp1.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin (e + f * x)) n * B * b * (2 * a * d * n + 2 * a * d + b * c * (2 * m) - 2 * b * c + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x) * (2 * m)))) / (d * (2 * n + (2 * m) + 2) * (a + b * I.sin (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin (e + f * x)) n * B * (c + d * I.sin (e + f * x)) * ((2 * m) - 2)) / (d * (2 * n + (2 * m) + 2) * (a + b * I.sin (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : m + n + 1 ≠ 0 := by
    rw [show m + n + 1 = (1 / 2) * (2 * n + (2 * m) + 2) by (field_simp; ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  rw [show 2 * n + (2 * m) + 2 = 2 * (m + n + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule011TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
