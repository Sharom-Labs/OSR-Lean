module

public import OSR.Rubi.Chapter04.Section04_03_03_01.ProofsRules006To010OfTwoPowersOfLinearInTanAndLinearInTanByReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction with
  id := "integration.rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):3"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0)] }

theorem rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors.conditions rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors.body rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors.result rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "A" = A, env "B" = B at *
  obtain ⟨hq1, H4, hn1⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have H2 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha, pow_eq_zero_iff (by decide : 2 ≠ 0)] using hq1
    exact (L.pow.ne_zero _ _ H8) (by simp [ha, hb])
  have H3 : b ≠ 0 := by
    intro hb
    exact H2 (by simpa [hb, pow_eq_zero_iff (by decide : 2 ≠ 0)] using hq1)
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : 2 * a ^ 2 * f * m ≠ 0 := by
    rw [show 2 * a ^ 2 * f * m = 2 * f * m * a ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨H10, hp2.1⟩, H10⟩, ⟨⟨⟨⟨H10, H8⟩, hn2⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H2))
      (H3)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H10 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m *
      (A * a ^ 2 * d - A * a * b * c - A * b ^ 2 * d * I.tan (e + f * x) ^ 2 - A * b ^ 2 * d + B *
      a ^ 2 * c + 2 * B * a ^ 2 * d * I.tan (e + f * x) + 2 * B * a * b * d * I.tan
      (e + f * x) ^ 2 + B * a * b * d)) / (2 * b * a ^ 2 * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
    .of_off_all_cuts (by decide) <| rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s ∈ (["a", "c", "d", "f", "m"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction,  ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate with
  id := "integration.rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):6"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.var "b") (.var "c"))) (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.conditions rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.body
        rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.result rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction,  rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
  obtain ⟨hq1, H4, H5, H7, hn1⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : d * f * (b * c + a * d) * (n + 1) ≠ 0 := by
    rw [show d * f * (b * c + a * d) * (n + 1) = (n + 1) * d * f * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H5)) (H4)) (H7)
  have hn3 : d * (b * c + a * d) * (n + 1) ≠ 0 := by
    rw [show d * (b * c + a * d) * (n + 1) = (n + 1) * d * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H5)) (H7)
  refine ⟨⟨⟨⟨H12, hp1.1⟩, H12, hp2.1⟩, H12⟩, ⟨⟨⟨⟨⟨H12, hp1.1⟩, H12, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H12 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H12 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * I.tan (e + f * x) * (-(A * a * c * d * m) - A * a * c * d * n - A * a * d ^
      2 * m * I.tan (e + f * x) + A * a * d ^ 2 * I.tan (e + f * x) - A * b * c * d * n * I.tan
      (e + f * x) - A * b * c * d * I.tan (e + f * x) + B * a * c ^ 2 * m - B * a * c ^ 2 + B * a *
      c * d * m * I.tan (e + f * x) - B * a * c * d * n * I.tan
      (e + f * x) - 2 * B * a * c * d * I.tan (e + f * x) - B * b * c * d * n * I.tan
      (e + f * x) ^ 2 - B * b * c * d * I.tan (e + f * x) ^ 2)) / (d * (n + 1) * (a + b * I.tan
      (e + f * x)) ^ 2 * (a * d + b * c))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : b * c + a * d ≠ 0 := fun h => H7 (by linear_combination h)
  have hn5 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show a * d + b * c = b * c + a * d by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : b * c + a * d = D2 at *
  generalize eD3 : n + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
    .of_off_all_cuts (by decide) <| rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s ∈ (["a", "c", "d", "f", "m"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction with
  id := "integration.rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):7"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "m") (.var "n")) (.int 0)] }

theorem rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.conditions rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.body rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.result rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨hq1, H4, H5, hn1⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.tan (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 1 + -1) (r := P.pow (a + b * I.tan (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : d * f * (m + n) ≠ 0 := by
    rw [show d * f * (m + n) = d * f * (m + n) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H4)) (hn1)
  have hn3 : d * (m + n) ≠ 0 := by
    rw [show d * (m + n) = d * (m + n) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨H12, hp1.1⟩, H12, H11⟩, H12⟩, ⟨⟨⟨⟨⟨H12, hp1.1⟩, H12, hp2.1⟩, hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H12 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H12 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan (e + f * x)) n * B * (c + d * I.tan (e + f * x)) * (m - 1)) / (d * (m + n) * (a + b * I.tan (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : m + n ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
    .of_off_all_cuts (by decide) <| rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s ∈ (["a", "c", "d", "f", "m"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction,  ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

/-- The recurrence on the domain of its written divisors. -/
def rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction with
  id := "integration.rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):8"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0)] }

theorem rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.conditions rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.body rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.result rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction,  AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, H4, hn1⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11⟩ := hF
  have H2 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha, pow_eq_zero_iff (by decide : 2 ≠ 0)] using hq1
    exact (L.pow.ne_zero _ _ H8) (by simp [ha, hb])
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : 2 * a * f * m ≠ 0 := by
    rw [show 2 * a * f * m = 2 * a * f * m by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (hn1)
  have hn3 : 2 * a ^ 2 * m ≠ 0 := by
    rw [show 2 * a ^ 2 * m = 2 * m * a ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨⟨H11, hp3.1⟩, H11, hp4.1⟩, H11⟩, ⟨⟨⟨⟨⟨H11, H8⟩, H11, H10⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H11 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H11 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * (A * a * c * m + A * a * d * m * I.tan (e + f * x) - A * a * d * n * I.tan
      (e + f * x) - A * b * d * n * I.tan (e + f * x) ^ 2 + 2 * B * a * c * m * I.tan
      (e + f * x) + 2 * B * a * d * m * I.tan (e + f * x) ^ 2 - B * a * d * n * I.tan
      (e + f * x) ^ 2 + B * b * c * m * I.tan (e + f * x) ^ 2 + B * b * d * m * I.tan
      (e + f * x) ^ 3 - B * b * d * n * I.tan (e + f * x) ^ 3))) / (2 * m * a ^ 2 * (a + b * I.tan
      (e + f * x)) * (c + d * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
    .of_off_all_cuts (by decide) <| rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then Complex.I else if s ∈ (["a", "c", "d", "f", "m"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction,  ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

end OSR.Rubi
