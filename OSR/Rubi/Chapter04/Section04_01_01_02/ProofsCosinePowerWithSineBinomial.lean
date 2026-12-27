module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules007To009OfCosPowerAndPowerOfLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Shift the power by integers without requiring its original order to be integral or half integral. -/
def rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReduction with
  id := "integration.rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.body rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨hq1, H2, hOrder⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H5)
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) p) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1
      (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := g * I.cos (e + f * x)) (e := p + 2) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x)) ^ 2) 1 2 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 2) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1
      (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : 2 * p + 2 ≠ 0 := fun h => hOrder (by linear_combination (1 / 2) * h)
  have hn2 : f * g * (p + 1) ≠ 0 := by
    rw [show f * g * (p + 1) = (1 / 2) * f * g * ((2 * p) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H1)) (hn1)
  have hn3 : g ^ 2 * (p + 1) ≠ 0 := by
    rw [show g ^ 2 * (p + 1) = (1 / 2) * ((2 * p) + 2) * g ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ H1)
  refine ⟨⟨hp5.1, hp6.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (g * I.cos
      (e + f * x)) p * b ^ 2) / (a + b * I.sin (e + f * x)) ^ 2) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (g * I.cos
      (e + f * x)) p)) / (a + b * I.sin (e + f * x)) ^ 2) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn4 : p + 1 ≠ 0 := by
    rw [show p + 1 = (1 / 2) * ((2 * p) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (a + b * X2) m = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule010CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Shift the power by integers without requiring its original order to be integral or half integral. -/
def rubi04_01_01_02Rule017CosPowerOverLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_02Rule017CosPowerOverLinearInSinReduction with
  id := "integration.rubi04_01_01_02Rule017CosPowerOverLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.var "p") (.int (-1))) (.int 0)] }

private theorem rubi04_01_01_02Rule017CosPowerOverLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule017CosPowerOverLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_01_02Rule017CosPowerOverLinearInSinReductionWithWrittenDivisors.body rubi04_01_01_02Rule017CosPowerOverLinearInSinReductionWithWrittenDivisors.result rubi04_01_01_02Rule017CosPowerOverLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule017CosPowerOverLinearInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule017CosPowerOverLinearInSinReductionWithWrittenDivisors, rubi04_01_01_02Rule017CosPowerOverLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨hq1, H2, hOrder⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hg := left_ne_zero_of_mul (L.pow.ne_zero _ _ H6)

  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H6)
  have H4 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by
      have hb2 : b ^ 2 = 0 := by simpa [ha, neg_eq_zero] using hq1
      by_contra hb; exact (pow_ne_zero _ hb) hb2
    exact H7 (by simp [ha, hb])
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow (g * I.cos (e + f * x)) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 2 * p - 2 ≠ 0 := fun h => hOrder (by linear_combination (1 / 2) * h)
  have hn2 : a * f * g * (p + -1 * 1) * (a + b * I.sin (e + f * x)) ≠ 0 := by
    rw [show a * f * g * (p + -1 * 1) * (a + b * I.sin (e + f * x)) = (1 / 2) * ((2 * p) - 2) * a * f * g * (a + b * I.sin (e + f * x)) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)) (H2)) (H1)) (H7)
  have hn3 : a * (p + -1 * 1) ≠ 0 := by
    rw [show a * (p + -1 * 1) = (1 / 2) * ((2 * p) - 2) * a by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H4)
  refine ⟨H6, ⟨⟨hp1.1, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (((-1) * 2 * P.pow (g * I.cos (e + f * x)) p * b ^ 2) / (((2 * p) - 2) * a * (a + b * I.sin (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (g * I.cos (e + f * x)) p) / (((2 * p) - 2) * a * (a + b * I.sin (e + f * x)) ^ 2)) hq1 ?_
  have hn4 : p + -1 * 1 ≠ 0 := by
    rw [show p + -1 * 1 = (1 / 2) * ((2 * p) - 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  rw [show (2 * p) - 2 = 2 * (p + -1 * 1) by ring]
  generalize I.cos (e + f * x) = X1 at *
  generalize P.pow (g * X1) p = X2 at *
  generalize I.sin (e + f * x) = X3 at *
  generalize eD1 : p + -1 * 1 = D1 at *
  generalize eD2 : a + b * X3 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_01_02Rule017CosPowerOverLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_02Rule017CosPowerOverLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule017CosPowerOverLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_02Rule017CosPowerOverLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_02Rule017CosPowerOverLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule017CosPowerOverLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Shift the power by integers without requiring its original order to be integral or half integral. -/
def rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReduction with
  id := "integration.rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.body rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨H3, hn1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow (g * I.cos
      (e + f * x)) p) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := g * I.cos (e + f * x)) (e := p + 2) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : f * g * (p + 1) ≠ 0 := by
    rw [show f * g * (p + 1) = f * g * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  have hn3 : g ^ 2 * (p + 1) ≠ 0 := by
    rw [show g ^ 2 * (p + 1) = (p + 1) * g ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H2)
  refine ⟨⟨hp4.1, hp5.1⟩, ⟨⟨⟨hp1.1, H8⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (P.pow (a + b * I.sin (e + f * x)) m * P.pow (g * I.cos (e + f * x)) p)
      (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (a + b * X2) m = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Shift the power by integers without requiring its original order to be integral or half integral. -/
def rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction with
  id := "integration.rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0), .ne (.var "b") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.body rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨H3, H5, hOrder⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hg := left_ne_zero_of_mul (L.pow.ne_zero _ _ H6)

  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 1) (r := P.pow
      (g * I.cos (e + f * x)) p * (g * I.cos (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) p * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 2) (r := P.pow
      (g * I.cos (e + f * x)) p * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : 2 * m + 2 ≠ 0 := fun h => hOrder (by linear_combination (1 / 2) * h)
  have hn2 : b * f * (m + 1) ≠ 0 := by
    rw [show b * f * (m + 1) = (1 / 2) * b * f * ((2 * m) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H3)) (hn1)
  have hn3 : b * (m + 1) ≠ 0 := by
    rw [show b * (m + 1) = (1 / 2) * b * ((2 * m) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination g * h)
  have hn5 : m + 1 ≠ 0 := by
    rw [show m + 1 = (1 / 2) * ((2 * m) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (a + b * X2) m = X4 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule027CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- Only the square relation and the written divisors are needed. -/
def rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0), .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.body
        rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionNondegenerate, rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨hq1, H2, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hg := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hx1 := L.pow.ne_zero _ _ H8

  have ha : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by
      have hb2 : b ^ 2 = 0 := by simpa [ha, neg_eq_zero] using hq1
      by_contra hb
      exact (pow_ne_zero _ hb) hb2
    exact hx1 (by simp [ha, hb])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H7 rfl (by push_cast; ring) (by simp)
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1)
    (r := P.pow (g * I.cos (e + f * x)) p) 1 0 H7 rfl (by push_cast; ring) (by simp)
  have hp5 := L.shift (v := g * I.cos (e + f * x)) (e := p + 2)
    (r := P.pow (g * I.cos (e + f * x)) p * (g * I.cos (e + f * x)) ^ 2) 1 2 H7 rfl
    (by push_cast; ring) (by simp)
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1)
    (r := P.pow (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
    (by push_cast; ring) (by simp)
  have hp6 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1)
    (r := P.pow (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
    (by push_cast; ring) (by simp)
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp5.1, hp6.1⟩, ⟨⟨⟨hp2.1, H8⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (ha) (H2)) (hg))
      (H6)⟩, mul_ne_zero (pow_ne_zero _ (hg)) (H6)⟩, ?_⟩
  have hcos := L.fn.cos_sq_eq (e + f * x)
  clear hp2 hp3 hp4 hp5 hp6 H7 H8
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (a + b * X2) m = X4 at *
  field_simp
  grind

theorem rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule009CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
