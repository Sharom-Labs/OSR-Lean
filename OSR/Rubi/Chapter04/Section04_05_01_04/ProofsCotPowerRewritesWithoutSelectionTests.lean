module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRules001To024
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_05_01_04.ProofsRules015To020WithPowersOfCotAndLinearInCsc
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! Cotangent powers with affine cosecant factors, without recurrence-selection tests. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #17: keep the conditions used by the formula. -/
def rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests : CalculusRule := { rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting with
  id := "integration.rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests"
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))] }

theorem rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.conditions rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.body rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.result
      rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests, rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨k, hk⟩ := hc
  obtain rfl : m = 2 * k := by linear_combination 2 * hk
  have e1 : (2 : 𝕜) * k * 2⁻¹ = k := by field_simp
  obtain ⟨⟨h1, hm⟩, h2, hu⟩ := hF
  have S0 := L.fn.csc_ne _ h2
  have h3 : -1 + I.fn .csc (c + d * x) ^ 2 = I.fn .cot (c + d * x) ^ 2 := by
    have h4 := L.fn.sq (c + d * x)
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -h4
  simp only [e1, h3, L.powDefined_two_mul_int_iff_ne_zero, L.pow_int_defined_iff_ne_zero, L.pow_two_mul_int, L.pow_int] at hm ⊢
  refine ⟨⟨⟨h2, hu⟩, h2, pow_ne_zero 2 hm⟩, ?_⟩
  rw [pow_two, pow_two, mul_zpow]
  ring

theorem rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests_holds_real : rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.conditions
    rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.body rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.result
      rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.integrals
  intro env hcs t hF
  simp [rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests, rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Section04_05_01_04.real_cot_eq,
    Section04_05_01_04.real_csc_eq, Section04_05_01_04.real_cot_defined_iff, Section04_05_01_04.real_csc_defined_iff] at *
  obtain ⟨k, hk⟩ := hcs
  rw [FieldInterpretation.real.toInt?_eq] at hk
  obtain rfl : m = 2 * (k : ℝ) := by linarith
  obtain ⟨⟨hT, hCt⟩, hS, hA⟩ := hF
  have e : ∀ x, Real.sin x ≠ 0 → -1 + (1 / Real.sin x) ^ 2 = Real.cot x ^ 2 := fun x hx => by
    rw [Real.cot_eq_cos_div_sin, div_pow, div_pow, Real.cos_sq' x]
    field_simp
    ring
  have hG : ∀ᶠ x in 𝓝 t, -1 + (1 / Real.sin (c + d * x)) ^ 2 ≠ 0 := (hS.and hCt).mono fun x h => by
    rw [e _ h.1]
    exact pow_ne_zero 2 (Toolkit.base_ne_zero_of_pow_defined h.2)
  refine ⟨⟨⟨hS, hA⟩, hS, hG.mono fun x h => Or.inr ⟨h, k, by ring⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  rw [e _ hS.self_of_nhds, Section04.rpow_two_mul_intCast (Real.cot _), show 2 * (k : ℝ) * 2⁻¹ = k by ring]
  exact mul_comm _ _

theorem rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests_holds_complex : rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.complex

/-- #18: keep the conditions used by the formula. -/
def rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests : CalculusRule := { rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting with
  id := "integration.rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests"
  conditions := [.eq (.var "m") (.int (-2))] }

theorem rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests.conditions rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests.body rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests.result
      rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests, rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  have hm := hc
  obtain rfl : m = ((-2 : ℤ) : 𝕜) := by rw [hm]; push_cast; ring
  have e1 : -(((-2 : ℤ) : 𝕜) * 2⁻¹) = ((1 : ℤ) : 𝕜) := by push_cast; linear_combination L.fn.half
  obtain ⟨⟨h1, hm⟩, h2, hu⟩ := hF
  have S0 := L.fn.csc_ne _ h2
  simp only [L.pow_int_defined_iff_ne_zero, L.pow_int] at hm
  have C0 : I.cos (c + d * x) ≠ 0 := by
    rw [L.fn.cot_eq] at hm
    exact left_ne_zero_of_mul hm
  have h3 : -1 + I.fn .sec (c + d * x) ^ 2 = (I.fn .cot (c + d * x) ^ 2)⁻¹ := by
    have h4 := L.fn.sq (c + d * x)
    rw [L.fn.sec_eq, L.fn.cot_eq]
    field_simp
    linear_combination -h4
  simp only [e1, h3, L.pow_int_defined_iff_ne_zero, L.pow_int]
  refine ⟨⟨⟨h2, hu⟩, L.fn.sec_of _ C0, inv_ne_zero (pow_ne_zero 2 hm)⟩, ?_⟩
  rw [zpow_one, zpow_neg, zpow_ofNat, mul_comm]

theorem rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests_holds_real : rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests.conditions rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests.body
      rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests.result rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests.integrals
  intro env hcs t hF
  simp [rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests, rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Section04_05_01_04.real_fn_cot_eq, Section04_05_01_04.real_fn_csc_eq, Section04_05_01_04.real_cot_defined_iff_duplicate, Section04_05_01_04.real_sec_eq,
    Section04_05_01_04.real_sec_defined_iff] at *
  subst m
  obtain ⟨⟨hS, hCt⟩, -, hA⟩ := hF
  have hC : ∀ᶠ x in 𝓝 t, Real.cos (c + d * x) ≠ 0 := (hS.and hCt).mono fun x h hc => by
    have := Toolkit.base_ne_zero_of_pow_defined h.2
    rw [Real.cot_eq_cos_div_sin, hc, zero_div] at this
    exact this rfl
  have e : ∀ x, Real.sin x ≠ 0 → Real.cos x ≠ 0 →
      -1 + (1 / Real.cos x) ^ 2 = Real.sin x ^ 2 / Real.cos x ^ 2 := fun x hs hc => by
    rw [Real.sin_sq]
    field_simp
    ring
  refine ⟨⟨⟨hS, hA⟩, hC, (hS.and hC).mono fun x h => Or.inr ⟨by
    rw [e _ h.1 h.2]
    exact div_ne_zero (pow_ne_zero 2 h.1) (pow_ne_zero 2 h.2), 1, by norm_num⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  have hs := hS.self_of_nhds
  have hc := hC.self_of_nhds
  rw [e _ hs hc, show -((-2 : ℝ) * 2⁻¹) = 1 by norm_num, Real.rpow_one,
    show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.cot_eq_cos_div_sin]
  field_simp

theorem rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests_holds_complex : rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.complex

/-- #20: keep the conditions used by the formula. -/
def rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests : CalculusRule := { rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting with
  id := "integration.rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests"
  conditions := [.int (.var "n"),
    .int (.var "m")] }

theorem rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.conditions rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.body rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.result
      rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests, rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨n, rfl⟩, ⟨m, rfl⟩⟩ := hc
  simp only [← Int.cast_add, L.pow_int_defined_iff_ne_zero, L.pow_int, L.fn.csc_eq, L.fn.cot_eq] at hF ⊢
  obtain ⟨⟨h1, hm⟩, h3, hu⟩ := hF
  have S0 := L.fn.csc_ne _ h3
  have h2 : a + b * (I.sin (c + d * x))⁻¹ =
      (b + a * I.sin (c + d * x)) * (I.sin (c + d * x))⁻¹ := by
    field_simp
    ring
  rw [h2] at hu ⊢
  simp only [mul_zpow, inv_zpow, zpow_add₀ S0]
  have s1 := zpow_ne_zero m S0
  have s2 := zpow_ne_zero n S0
  refine ⟨⟨⟨left_ne_zero_of_mul hm, left_ne_zero_of_mul hu⟩, S0, mul_ne_zero s1 s2⟩, ?_⟩
  field_simp

theorem rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests_holds_real : rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests_holds_complex : rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewritingWithoutSelectionTests_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
