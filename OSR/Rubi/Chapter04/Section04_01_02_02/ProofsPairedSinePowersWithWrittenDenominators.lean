module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules017To031WithPowersOfCosAndLinearInSin
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsTwoAffineSinePowerRecurrencesWithoutOrderTests
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Cosine and paired sine powers with the written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written rule without tests selecting which exponent to reduce. -/
def rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators : CalculusRule := { rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReduction with
  id := "integration.rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:13"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators_holds_real :
    rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_real

theorem rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators_holds_complex :
    rubi04_01_02_02Rule013CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_complex

/-- The written rule without tests selecting which exponent to reduce. -/
def rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators : CalculusRule := { rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction with
  id := "integration.rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:17"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators.conditions rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators.body rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators.result rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators, rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, H1, H3⟩ := hc
  have H6 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using hq2
    exact (L.pow.ne_zero _ _ hF.1.2) (by simp [ha, hb])
  have H2 : g ≠ 0 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hF.1.1)).1
  have H5 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hq2
    exact H6 hb
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow (g * I.cos
      (e + f * x)) p) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1
      (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H11, hp5.1⟩, H13⟩, ⟨⟨⟨⟨hp1.1, H12⟩, H13⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (H5)
      (H3)) (H2)) (H1)⟩, mul_ne_zero (H5) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * P.pow (g * I.cos (e + f * x)) p * b ^ 2 *
      (2 * a * n + a * p - a * (m + n + p + 1) + a - b * p * I.sin (e + f * x) + b * I.sin (e + f * x) *
      (m + n + p + 1) - b * I.sin (e + f * x))) / (a * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)) * (2 * n + p - 2 * (m + n + p + 1) + 1))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * P.pow (g * I.cos (e + f * x)) p *
      (2 * a * n + a * p - a * (m + n + p + 1) + a - b * p * I.sin (e + f * x) + b * I.sin (e + f * x) *
      (m + n + p + 1) - b * I.sin (e + f * x)))) / (a * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)) * (2 * n + p - 2 * (m + n + p + 1) + 1))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X2 at *; field_simp; ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show 2 * n + p - 2 * (m + n + p + 1) + 1 = -1 * (2 * (m) + p + 1) by ring]
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (-(a * d) / b + d * X2) n = X4 at *
  generalize P.pow (a + b * X2) m = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : -(a * d) / b + d * X2 = D2 at *
  generalize eD3 : 2 * (m) + p + 1 = D3 at *
  generalize eD4 : a - b * X2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators_holds_real : rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators.HoldsForAllExponents .real := rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators_holds_complex : rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators_holds_of_laws InterpretationLaws.complex

/-- The written rule without tests selecting which exponent to reduce. -/
def rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators : CalculusRule := { rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction with
  id := "integration.rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m:19"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators.conditions rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators.body rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators.result rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators, rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, H1, H3⟩ := hc
  have H6 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using hq2
    exact (L.pow.ne_zero _ _ hF.1.2) (by simp [ha, hb])
  have H2 : g ≠ 0 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hF.1.1)).1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos
      (e + f * x)) (p) * (g * I.cos (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow
      (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow
      (g * I.cos (e + f * x)) (p)) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1 + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) (m) * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1
      (-2) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r :=
      P.pow (-(a * d) / b + d * I.sin (e + f * x)) (n) * (-(a * d) / b + d * I.sin
      (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H10, hp2.1⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H12⟩, mul_ne_zero (mul_ne_zero (H3) (H2)) (H1)⟩,
      H1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) (n) * P.pow
      (a + b * I.sin (e + f * x)) (m) * P.pow (g * I.cos (e + f * x))
      (p) * b ^ 2 * (a * (2 * m) - a * (2 * n) - 2 * a - b * I.sin (e + f * x) *
      (2 * m) - b * I.sin (e + f * x) * (2 * n) + 2 * b * I.sin (e + f * x)))) / ((a - b * I.sin
      (e + f * x)) * ((2 * m) + (2 * n) + (2 * p)) * (a + b * I.sin (e + f * x)) ^ 2))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) (n) * P.pow
      (a + b * I.sin (e + f * x)) (m) * P.pow (g * I.cos (e + f * x)) (p) *
      (a * (2 * m) - a * (2 * n) - 2 * a - b * I.sin (e + f * x) * (2 * m) - b * I.sin
      (e + f * x) * (2 * n) + 2 * b * I.sin (e + f * x))) / ((a - b * I.sin (e + f * x)) *
      ((2 * m) + (2 * n) + (2 * p)) * (a + b * I.sin (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X2 at *; field_simp; ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show (2 * m) + (2 * n) + (2 * p) = 2 * (m + n + p) by ring]
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) (p) = X3 at *
  generalize P.pow (a + b * X2) (m) = X4 at *
  generalize P.pow (-(a * d) / b + d * X2) (n) = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : -(a * d) / b + d * X2 = D2 at *
  generalize eD3 : m + n + p = D3 at *
  generalize eD4 : a - b * X2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators_holds_real : rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators.HoldsForAllExponents .real := rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators_holds_complex : rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule019CosPowerTimesTwoPowersOfLinearInSinReductionWithWrittenDenominators_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
