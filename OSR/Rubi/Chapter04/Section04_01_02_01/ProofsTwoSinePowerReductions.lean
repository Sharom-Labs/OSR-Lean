module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules061To063OfPowersOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! Two affine powers in sine, with the domains of the written formulas. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 6: retain only the conditions needed by the written formula. -/
def rubi04_01_02_01Rule006TwoPowersOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_02_01Rule006TwoPowersOfLinearInSinReduction with
  id := "integration.rubi04_01_02_01Rule006TwoPowersOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1)) (.int 0)] }

theorem rubi04_01_02_01Rule006TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule006TwoPowersOfLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_02_01Rule006TwoPowersOfLinearInSinReductionWithWrittenDivisors.body rubi04_01_02_01Rule006TwoPowersOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_02_01Rule006TwoPowersOfLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule006TwoPowersOfLinearInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule006TwoPowersOfLinearInSinReductionWithWrittenDivisors, rubi04_01_02_01Rule006TwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, H3, hn1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have H2 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using hq2
    exact (L.pow.ne_zero _ _ H7) (by simp [ha, hb])
  obtain rfl : c = -(a * d) / b := (eq_div_iff H2).2 (by linear_combination hq1)
  have H6 : d ≠ 0 := fun hd => (L.pow.ne_zero _ _ H8) (by simp [hd])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp)
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp)
  have hp4 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : f * (2 * n + 1) ≠ 0 := by
    rw [show f * (2 * n + 1) = f * (2 * n + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  have hn3 : d * (2 * n + 1) ≠ 0 := by
    rw [show d * (2 * n + 1) = d * (2 * n + 1) by ring]
    exact mul_ne_zero (H6) (hn1)
  refine ⟨⟨hp2.1, hp5.1⟩, ⟨⟨⟨hp2.1, H8⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin (e + f * x)) m * b ^ 2 * (2 * a * n - 2 * a *
      (m - 1 / 2) + a + 2 * b * n * I.sin (e + f * x) + 2 * b * I.sin (e + f * x) *
      (m - 1 / 2) - b * I.sin (e + f * x))) / ((2 * n + 1) * (a - b * I.sin (e + f * x)) *
      (a + b * I.sin (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin (e + f * x)) m * (2 * a * n - 2 * a *
      (m - 1 / 2) + a + 2 * b * n * I.sin (e + f * x) + 2 * b * I.sin (e + f * x) *
      (m - 1 / 2) - b * I.sin (e + f * x)))) / ((2 * n + 1) * (a - b * I.sin (e + f * x)) *
      (a + b * I.sin (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn6 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize P.pow (a + b * X1) m = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : 2 * n + 1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_02_01Rule006TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_real : rubi04_01_02_01Rule006TwoPowersOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_01_02_01Rule006TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule006TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_02_01Rule006TwoPowersOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule006TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 61: retain only the conditions needed by the written formula. -/
def rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "m") (.var "n")) (.int 0)] }

theorem rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionWithWrittenDivisors.body
        rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionWithWrittenDivisors, rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate, rubi04_01_02_01Rule061TwoPowersOfLinearInSinReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
      env "d" = d, env "n" = n at *
  obtain ⟨H5, H6, H8⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 2) (r := P.pow (a + b * I.sin
      (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 2 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 3)⁻¹) 1 (-3) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 3) (r := P.pow (a + b * I.sin
      (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 3)⁻¹) 1 (-3) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, H10⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H6) (H5)) (H8)⟩, mul_ne_zero
      (H6) (H8)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * b ^ 2 * (a * d * n + a * d + b * c * m - 2 * b * c + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x) - b * d * I.sin (e + f * x)))) / (d * (m + n) *
      (a + b * I.sin (e + f * x)) ^ 3)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_real : rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
    rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 67: retain only the conditions needed by the written formula. -/
def rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_02_01Rule067TwoPowersOfLinearInSinReduction with
  id := "integration.rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionWithWrittenDivisors.body rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionWithWrittenDivisors, rubi04_01_02_01Rule067TwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H2, H5, hn7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow
      (c + d * I.sin (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) (m)) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1 + -1) (r :=
      P.pow (c + d * I.sin (e + f * x)) n * ((c + d * I.sin (e + f * x)) ^ 2)⁻¹) 1
      (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 2) (r := P.pow
      (c + d * I.sin (e + f * x)) n * ((c + d * I.sin (e + f * x)) ^ 2)⁻¹) 1
      (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : 2 * m + 2 ≠ 0 := fun h => hn7 (by linear_combination (1 / 2) * h)
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : f * (m + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show f * (m + 1) * (a ^ 2 + -1 * b ^ 2) = (1 / 2) * ((2 * m) + 2) * f *
        (a - b) * (a + b) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H5)) (hn2)) (hn3)
  have hn5 : (m + 1) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show (m + 1) * (a ^ 2 + -1 * b ^ 2) = (1 / 2) * ((2 * m) + 2) * (a - b) *
        (a + b) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3)
  refine ⟨⟨hp1.1, hp5.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn4⟩, hn5⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) (m) * P.pow (c + d * I.sin
      (e + f * x)) n * (a * d - b * c) * (a * d * (2 * n) - 2 * a * d + b * c *
      (2 * m) + 2 * b * c + b * d * I.sin (e + f * x) * (2 * m) + b * d * I.sin (e + f * x) *
      (2 * n))) / (((2 * m) + 2) * (a - b) * (a + b) * (c + d * I.sin (e + f * x)) ^ 2))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  rw [show (2 * m) + 2 = 2 * (m + 1) by ring]
  have hn7 : a - b ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn8 : a + b ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : a ^ 2 + -1 * b ^ 2 = D3 at *
  generalize eD4 : a - b = D4 at *
  generalize eD5 : a + b = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_real : rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule067TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 70: retain only the conditions needed by the written formula. -/
def rubi04_01_02_01Rule070TwoPowersOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_02_01Rule070TwoPowersOfLinearInSinReduction with
  id := "integration.rubi04_01_02_01Rule070TwoPowersOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_02_01Rule070TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule070TwoPowersOfLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_02_01Rule070TwoPowersOfLinearInSinReductionWithWrittenDivisors.body rubi04_01_02_01Rule070TwoPowersOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_02_01Rule070TwoPowersOfLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule070TwoPowersOfLinearInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule070TwoPowersOfLinearInSinReductionWithWrittenDivisors, rubi04_01_02_01Rule070TwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H5, hn7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (c + d * I.sin (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) (m)) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow
      (c + d * I.sin (e + f * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * m + 2 ≠ 0 := fun h => hn7 (by linear_combination (1 / 2) * h)
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn5 : f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show f * (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) = (-1 / 2) *
        ((2 * m) + 2) * f * (a - b) * (a + b) * (a * d - b * c) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H5)) (hn2)) (hn3)) (hn4)
  have hn6 : (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * a * d) * (a ^ 2 + -1 * b ^ 2) = (-1 / 2) *
        ((2 * m) + 2) * (a - b) * (a + b) * (a * d - b * c) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3))
        (hn4)
  refine ⟨⟨hp1.1, H9⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn5⟩, hn6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) (m) * P.pow (c + d * I.sin
      (e + f * x)) n * b ^ 2 * (a * d * (2 * n) + 2 * a * d + b * c *
      (2 * m) + 2 * b * c + b * d * I.sin (e + f * x) * (2 * m) + b * d * I.sin (e + f * x) *
      (2 * n) + 4 * b * d * I.sin (e + f * x))) / (((2 * m) + 2) * (a - b) * (a + b) *
      (a * d - b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  rw [show (2 * m) + 2 = 2 * (m + 1) by ring]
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
  field_simp
  ring

theorem rubi04_01_02_01Rule070TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_real : rubi04_01_02_01Rule070TwoPowersOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_01_02_01Rule070TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule070TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_02_01Rule070TwoPowersOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule070TwoPowersOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


end

end OSR.Rubi
