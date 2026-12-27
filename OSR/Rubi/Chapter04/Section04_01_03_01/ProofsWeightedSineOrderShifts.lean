module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRules024To025OfTwoPowersOfLinearInSinAndLinearInSinByReduction
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules026To046WithPowersOfLinearInSinOrCos
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Only the domain of the written recurrence and its algebraic relations are needed. -/
def rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction with
  id := "integration.rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

private theorem rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.body rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.result rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors, rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, H5, hn1⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have ha0 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0) |>.1 (by simpa [ha, neg_eq_zero] using hq1)
    exact (L.pow.ne_zero _ _ H9) (by simp [ha, hb])
  have hb0 : b ≠ 0 := by
    intro hb
    exact (pow_ne_zero 2 ha0) (by simpa [hb] using hq1)
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : a * f * (2 * m + 1) ≠ 0 := by
    rw [show a * f * (2 * m + 1) = a * f * ((2 * m) + 1) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (ha0) (H5)) (hn1)
  have hn3 : a * b * (2 * m + 1) ≠ 0 := by
    rw [show a * b * (2 * m + 1) = a * b * ((2 * m) + 1) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (ha0) (hb0)) (hn1)
  refine ⟨⟨hp3.1, hp4.1⟩, ⟨⟨⟨H9, H10⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * (-(A * b) + B * a) * (2 * a * d * n + b * c *
      (2 * m) + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x) * (2 * m)))) /
      (2 * a * ((2 * m) + 1) * (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x))))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * ((-1) * 2 * A * a * d * n - A * b * c * (2 * m) - 2 * A * b * d * n * I.sin
      (e + f * x) - A * b * d * I.sin (e + f * x) * (2 * m) + B * a * c *
      (2 * m) - 2 * B * a * d * n * I.sin (e + f * x) + B * a * d * I.sin (e + f * x) *
      (2 * m) - 2 * B * b * d * n * I.sin (e + f * x) ^ 2)) / (2 * a * b * ((2 * m) + 1) *
      (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx2 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show (2 * m) + 1 = 2 * m + 1 by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  generalize eD3 : 2 * m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Only the domain of the written recurrence and its algebraic relations are needed. -/
def rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction with
  id := "integration.rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

private theorem rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.body rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.result rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors, rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, H1, H5, hn1⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have ha0 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0) |>.1 (by simpa [ha, neg_eq_zero] using hq1)
    exact (L.pow.ne_zero _ _ H10) (by simp [ha, hb])
  have hb0 : b ≠ 0 := by
    intro hb
    exact (pow_ne_zero 2 ha0) (by simpa [hb] using hq1)
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : a * f * (2 * m + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show a * f * (2 * m + 1) * (b * c + -1 * a * d) = (-1) *
        ((2 * m) + 1) * a * f * (a * d - b * c) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (ha0)) (H5)) (hn2)
  have hn4 : a * (2 * m + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show a * (2 * m + 1) * (b * c + -1 * a * d) = (-1) * ((2 * m) + 1) * a *
        (a * d - b * c) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (ha0)) (hn2)
  refine ⟨⟨hp4.1, H11⟩, ⟨⟨⟨H10, hp1.1⟩, hn3⟩, hn4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * b * (-(A * b) + B * a) * (2 * a * d * n + 2 * a * d + b * c *
      (2 * m) + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x) *
      (2 * m) + 2 * b * d * I.sin (e + f * x))) / (2 * a * ((2 * m) + 1) * (a + b * I.sin
      (e + f * x)) * (a * d - b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * ((-1) * 2 * A * a * d * n - 2 * A * a * d - A * b * c *
      (2 * m) - 2 * A * b * d * n * I.sin (e + f * x) - A * b * d * I.sin (e + f * x) *
      (2 * m) - 2 * A * b * d * I.sin (e + f * x) + B * a * c *
      (2 * m) - 2 * B * a * d * n * I.sin (e + f * x) + B * a * d * I.sin (e + f * x) *
      (2 * m) - 2 * B * a * d * I.sin (e + f * x) - 2 * B * b * d * n * I.sin
      (e + f * x) ^ 2 - 2 * B * b * d * I.sin (e + f * x) ^ 2))) / (2 * a * ((2 * m) + 1) *
      (a + b * I.sin (e + f * x)) * (a * d - b * c))) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show (2 * m) + 1 = 2 * m + 1 by ring]
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  generalize eD3 : b * c + -1 * a * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Only the domain of the written recurrence and its algebraic relations are needed. -/
def rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.var "B") (.int 0), .ne (.var "f") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)] }

private theorem rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.body
        rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.result rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors, rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨-, H5, H6, H9⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 2) (r := P.pow (a + b * I.sin
      (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H6) (H5)) (H9)⟩, mul_ne_zero
      (H6) (H9)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * B * b * (a * d * n + a * d + b * c * m - b * c + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x)))) / (d * (m + n + 1) * (a + b * I.sin
      (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule025TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Only the domain of the written recurrence and its algebraic relations are needed. -/
def rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReduction with
  id := "integration.rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.body rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.result rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors, rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨H1, H2, H5, hn1⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := 1 + n) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := 1 + n + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn5 : f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) = (-1) * (m + 1) * f *
        (a - b) * (a + b) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H5)) (hn2)) (hn3)) (hn4)
  have hn6 : (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) = (-1) * (m + 1) * (a - b) *
        (a + b) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3))
        (hn4)
  refine ⟨⟨hp1.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn5⟩, hn6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * b * (-(A * b) + B * a) * (a * d * n + a * d + b * c * m + b * c + b * d * m
      * I.sin (e + f * x) + b * d * n * I.sin (e + f * x) + 2 * b * d * I.sin (e + f * x)))) /
      ((m + 1) * (a - b) * (a + b) * (a * d - b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn7 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn8 : a - b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn9 : a + b ≠ 0 := fun h => hn3 (by linear_combination h)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : a ^ 2 + -1 * b ^ 2 = D3 at *
  generalize eD4 : a - b = D4 at *
  generalize eD5 : a + b = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

theorem rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule035TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
