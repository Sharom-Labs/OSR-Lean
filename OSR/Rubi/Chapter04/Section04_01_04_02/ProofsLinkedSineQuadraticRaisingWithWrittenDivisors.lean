module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_02.StatedRules001To014WithPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Linked sine powers with a quadratic weight and only the written divisors -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy with
  id := "integration.rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):7"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

theorem rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors.conditions rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors.body
        rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors.result rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors, rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨hq1, hq2, H3, hn1⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hU := L.pow.ne_zero _ _ H9
  have H1 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hq2
    simp [ha, hb] at hU
  have H2 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using hq2
    simp [ha, hb] at hU
  obtain rfl : c = -(a * d) / b := (eq_div_iff H2).2 (by linear_combination hq1)
  have H5 : d ≠ 0 := by
    have hV := L.pow.ne_zero _ _ H10
    intro hd
    simp [hd] at hV
  have hp1 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_zero, pow_one,
            mul_one])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : 2 * b * (-(a * d) / b) * f * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * f * (2 * m + 1) = (-2) * a * d * f * (2 * m + 1) by
        (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H5)) (H3)) (hn1)
  have hn3 : 2 * b * (-(a * d) / b) * d * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * d * (2 * m + 1) = (-2) * a * (2 * m + 1) * d ^ 2 by
        (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)) (pow_ne_zero _ H5)
  refine ⟨⟨hp4.1, H10⟩, ⟨⟨⟨H9, hp1.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A * a - B * b + C * a) * (a * m - a * n - a - b * m * I.sin
      (e + f * x) - b * n * I.sin (e + f * x) - b * I.sin (e + f * x))) / (2 * a * (2 * m + 1) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A * a ^ 2 * m + A * a ^ 2 + A * a * b * m * I.sin
      (e + f * x) - A * a * b * n * I.sin (e + f * x) - A * a * b * I.sin
      (e + f * x) - 2 * A * b ^ 2 * m * I.sin (e + f * x) ^ 2 - A * b ^ 2 * n * I.sin
      (e + f * x) ^ 2 - 2 * A * b ^ 2 * I.sin (e + f * x) ^ 2 + B * a * b * m - B * a * b * n - B *
      a * b - B * b ^ 2 * m * I.sin (e + f * x) - B * b ^ 2 * n * I.sin
      (e + f * x) - B * b ^ 2 * I.sin (e + f * x) - C * a ^ 2 * m + C * a * b * m * I.sin
      (e + f * x) - C * a * b * n * I.sin (e + f * x) - C * a * b * I.sin
      (e + f * x) - C * b ^ 2 * n * I.sin (e + f * x) ^ 2 - C * b ^ 2 * I.sin (e + f * x) ^ 2)) /
      (2 * a * (2 * m + 1) * b ^ 2 * (a + b * I.sin (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_holds_real : rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_instance_real :
    let r := rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors
    let env : String → ℝ := fun s =>
      if s = "x" ∨ s = "e" ∨ s = "m" then 0 else if s = "d" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors, rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real]

theorem rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_holds_complex : rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors_instance_complex :
    let r := rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors
    let env : String → ℂ := fun s =>
      if s = "x" ∨ s = "e" ∨ s = "m" then 0 else if s = "d" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyWithWrittenDivisors, rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]

def rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction with
  id := "integration.rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m:8"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0)), .eq (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2))))) (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.conditions rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.body rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.result rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨hq1, hq2, H3, hn1⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hU := L.pow.ne_zero _ _ H8
  have H1 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hq2
    simp [ha, hb] at hU
  have H2 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using hq2
    simp [ha, hb] at hU
  obtain rfl : c = -(a * d) / b := (eq_div_iff H2).2 (by linear_combination hq1)
  have H5 : d ≠ 0 := by
    have hV := L.pow.ne_zero _ _ H9
    intro hd
    simp [hd] at hV
  have hp1 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_zero, pow_one,
            mul_one])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : 2 * b * (-(a * d) / b) * f * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * f * (2 * m + 1) = (-2) * a * d * f * (2 * m + 1) by
        (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H5)) (H3)) (hn1)
  have hn3 : 2 * b * (-(a * d) / b) * d * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * d * (2 * m + 1) = (-2) * a * (2 * m + 1) * d ^ 2 by
        (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)) (pow_ne_zero _ H5)
  refine ⟨⟨hp4.1, H9⟩, ⟨⟨⟨H8, hp1.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A + C) * (a * m - a * n - a - b * m * I.sin (e + f * x) - b * n * I.sin
      (e + f * x) - b * I.sin (e + f * x))) / (2 * (2 * m + 1) * (a + b * I.sin (e + f * x))))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A * a ^ 2 * m + A * a ^ 2 + A * a * b * m * I.sin
      (e + f * x) - A * a * b * n * I.sin (e + f * x) - A * a * b * I.sin
      (e + f * x) - 2 * A * b ^ 2 * m * I.sin (e + f * x) ^ 2 - A * b ^ 2 * n * I.sin
      (e + f * x) ^ 2 - 2 * A * b ^ 2 * I.sin (e + f * x) ^ 2 - C * a ^ 2 * m + C * a * b * m *
      I.sin (e + f * x) - C * a * b * n * I.sin (e + f * x) - C * a * b * I.sin
      (e + f * x) - C * b ^ 2 * n * I.sin (e + f * x) ^ 2 - C * b ^ 2 * I.sin (e + f * x) ^ 2)) /
      (2 * a * (2 * m + 1) * b ^ 2 * (a + b * I.sin (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_real : rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors
    let env : String → ℝ := fun s =>
      if s = "x" ∨ s = "e" ∨ s = "m" then 0 else if s = "d" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real]

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_complex : rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors
    let env : String → ℂ := fun s =>
      if s = "x" ∨ s = "e" ∨ s = "m" then 0 else if s = "d" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReduction, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]

def rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy with
  id := "integration.rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):8"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors.conditions rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors.body
        rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors.result rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors, rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨hq1, hq2, H3, hn1⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hU := L.pow.ne_zero _ _ H8
  have H1 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hq2
    simp [ha, hb] at hU
  have H2 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using hq2
    simp [ha, hb] at hU
  obtain rfl : c = -(a * d) / b := (eq_div_iff H2).2 (by linear_combination hq1)
  have H5 : d ≠ 0 := by
    have hV := L.pow.ne_zero _ _ H9
    intro hd
    simp [hd] at hV
  have hp1 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_zero, pow_one,
            mul_one])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : 2 * b * (-(a * d) / b) * f * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * f * (2 * m + 1) = (-2) * a * d * f * (2 * m + 1) by
        (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H5)) (H3)) (hn1)
  have hn3 : 2 * b * (-(a * d) / b) * d * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * d * (2 * m + 1) = (-2) * a * (2 * m + 1) * d ^ 2 by
        (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)) (pow_ne_zero _ H5)
  refine ⟨⟨hp4.1, H9⟩, ⟨⟨⟨H8, hp1.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A + C) * (a * m - a * n - a - b * m * I.sin (e + f * x) - b * n * I.sin
      (e + f * x) - b * I.sin (e + f * x))) / (2 * (2 * m + 1) * (a + b * I.sin (e + f * x))))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A * a ^ 2 * m + A * a ^ 2 + A * a * b * m * I.sin
      (e + f * x) - A * a * b * n * I.sin (e + f * x) - A * a * b * I.sin
      (e + f * x) - 2 * A * b ^ 2 * m * I.sin (e + f * x) ^ 2 - A * b ^ 2 * n * I.sin
      (e + f * x) ^ 2 - 2 * A * b ^ 2 * I.sin (e + f * x) ^ 2 - C * a ^ 2 * m + C * a * b * m *
      I.sin (e + f * x) - C * a * b * n * I.sin (e + f * x) - C * a * b * I.sin
      (e + f * x) - C * b ^ 2 * n * I.sin (e + f * x) ^ 2 - C * b ^ 2 * I.sin (e + f * x) ^ 2)) /
      (2 * a * (2 * m + 1) * b ^ 2 * (a + b * I.sin (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors_holds_real : rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors_instance_real :
    let r := rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors
    let env : String → ℝ := fun s =>
      if s = "x" ∨ s = "e" ∨ s = "m" then 0 else if s = "d" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors, rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real]

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors_holds_complex : rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors_instance_complex :
    let r := rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors
    let env : String → ℂ := fun s =>
      if s = "x" ∨ s = "e" ∨ s = "m" then 0 else if s = "d" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopyWithWrittenDivisors, rubi04_01_04_02Rule008TwoPowersOfLinearInSinTimesQuadraticBinomialInSinReductionListCopy, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]

end

end OSR.Rubi
