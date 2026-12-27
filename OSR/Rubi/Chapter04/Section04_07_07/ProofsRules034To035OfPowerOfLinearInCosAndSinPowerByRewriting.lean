module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules001To042
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.7.7: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_07Rule034ExpTimesSinPowerTimesPowerOfLinearInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule034ExpTimesSinPowerTimesPowerOfLinearInCosRewriting.conditions rubi04_07_07Rule034ExpTimesSinPowerTimesPowerOfLinearInCosRewriting.body rubi04_07_07Rule034ExpTimesSinPowerTimesPowerOfLinearInCosRewriting.result
      rubi04_07_07Rule034ExpTimesSinPowerTimesPowerOfLinearInCosRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_07Rule034ExpTimesSinPowerTimesPowerOfLinearInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hfg, ⟨m, rfl⟩, ⟨n, rfl⟩, hmn, -⟩ := hc
  obtain rfl : n = -m := by
    have h : ((m + n : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) := by push_cast; simpa using hmn
    have := Int.cast_injective h
    omega
  obtain rfl : f = g := by linear_combination hfg
  simp only [Int.cast_neg, L.pow_int_defined_iff_ne_zero, L.powDefined_neg_int_iff_ne_zero, L.pow_int, L.pow_neg_int] at hF ⊢
  obtain ⟨⟨hF1, hs⟩, hu⟩ := hF
  have h1 : I.sin (d + e * x) = 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) * I.cos (d * 2⁻¹ + e * x * 2⁻¹) := by
    rw [← L.fn.sin_two]
    congr 1
    field_simp
  have h2 : I.cos (d + e * x) = 1 - 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    field_simp
  have h3 := L.fn.sq (d * 2⁻¹ + e * x * 2⁻¹)
  rw [h1] at hs ⊢
  rw [h2] at hu ⊢
  have S0 := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
  have C0 := right_ne_zero_of_mul hs
  have T0 : I.tan (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    rw [L.fn.tan_eq]
    exact mul_ne_zero S0 (inv_ne_zero C0)
  have h4 : f + f * (1 - 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) =
      2 * f * I.cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by linear_combination (-2 * f) * h3
  rw [h4] at hu ⊢
  have f0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
  refine ⟨⟨hF1, L.fn.tan_of _ C0, T0⟩, f0, ?_⟩
  have h5 : 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) * I.cos (d * 2⁻¹ + e * x * 2⁻¹) *
      (2 * f * I.cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2)⁻¹ = I.sin (d * 2⁻¹ + e * x * 2⁻¹) * (I.cos (d * 2⁻¹ + e * x * 2⁻¹))⁻¹ * f⁻¹ := by
    generalize I.sin (d * 2⁻¹ + e * x * 2⁻¹) = s at *
    generalize I.cos (d * 2⁻¹ + e * x * 2⁻¹) = t at *
    field_simp
  have h6 := congrArg (· ^ m) h5
  rw [L.fn.tan_eq]
  simp only [mul_zpow, inv_zpow] at h6 ⊢
  linear_combination (-(P.pow F (c * (a + b * x)))) * h6

theorem rubi04_07_07Rule034ExpTimesSinPowerTimesPowerOfLinearInCosRewriting_holds_real : rubi04_07_07Rule034ExpTimesSinPowerTimesPowerOfLinearInCosRewriting.HoldsForAllExponents .real :=
  rubi04_07_07Rule034ExpTimesSinPowerTimesPowerOfLinearInCosRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_07_07Rule034ExpTimesSinPowerTimesPowerOfLinearInCosRewriting_holds_off_all_cuts : rubi04_07_07Rule034ExpTimesSinPowerTimesPowerOfLinearInCosRewriting.HoldsOffAllCuts .complex :=
  rubi04_07_07Rule034ExpTimesSinPowerTimesPowerOfLinearInCosRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_07Rule035ExpTimesSinPowerTimesPowerOfLinearInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule035ExpTimesSinPowerTimesPowerOfLinearInCosRewriting.conditions rubi04_07_07Rule035ExpTimesSinPowerTimesPowerOfLinearInCosRewriting.body rubi04_07_07Rule035ExpTimesSinPowerTimesPowerOfLinearInCosRewriting.result
      rubi04_07_07Rule035ExpTimesSinPowerTimesPowerOfLinearInCosRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_07Rule035ExpTimesSinPowerTimesPowerOfLinearInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hfg, ⟨m, rfl⟩, ⟨n, rfl⟩, hmn, -⟩ := hc
  obtain rfl : n = -m := by
    have h : ((m + n : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) := by push_cast; simpa using hmn
    have := Int.cast_injective h
    omega
  obtain rfl : g = -f := by linear_combination hfg
  simp only [Int.cast_neg, L.pow_int_defined_iff_ne_zero, L.powDefined_neg_int_iff_ne_zero, L.pow_int, L.pow_neg_int] at hF ⊢
  obtain ⟨⟨hF1, hs⟩, hu⟩ := hF
  have h1 : I.sin (d + e * x) = 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) * I.cos (d * 2⁻¹ + e * x * 2⁻¹) := by
    rw [← L.fn.sin_two]
    congr 1
    field_simp
  have h2 : I.cos (d + e * x) = 1 - 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    rw [← L.fn.cos_two]
    congr 1
    field_simp
  have h3 := L.fn.sq (d * 2⁻¹ + e * x * 2⁻¹)
  rw [h1] at hs ⊢
  rw [h2] at hu ⊢
  have S0 := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
  have C0 := right_ne_zero_of_mul hs
  have T0 : I.fn .cot (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    rw [L.fn.cot_eq]
    exact mul_ne_zero C0 (inv_ne_zero S0)
  have h4 : f - f * (1 - 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) =
      2 * f * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by ring
  simp only [neg_mul, ← sub_eq_add_neg] at hu ⊢
  rw [h4] at hu ⊢
  have f0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
  refine ⟨⟨hF1, L.fn.cot_of _ S0, T0⟩, f0, ?_⟩
  have h5 : 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) * I.cos (d * 2⁻¹ + e * x * 2⁻¹) *
      (2 * f * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2)⁻¹ = I.cos (d * 2⁻¹ + e * x * 2⁻¹) * (I.sin (d * 2⁻¹ + e * x * 2⁻¹))⁻¹ * f⁻¹ := by
    generalize I.sin (d * 2⁻¹ + e * x * 2⁻¹) = s at *
    generalize I.cos (d * 2⁻¹ + e * x * 2⁻¹) = t at *
    field_simp
  have h6 := congrArg (· ^ m) h5
  rw [L.fn.cot_eq]
  simp only [mul_zpow, inv_zpow] at h6 ⊢
  linear_combination (-(P.pow F (c * (a + b * x)))) * h6

theorem rubi04_07_07Rule035ExpTimesSinPowerTimesPowerOfLinearInCosRewriting_holds_real : rubi04_07_07Rule035ExpTimesSinPowerTimesPowerOfLinearInCosRewriting.HoldsForAllExponents .real :=
  rubi04_07_07Rule035ExpTimesSinPowerTimesPowerOfLinearInCosRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_07_07Rule035ExpTimesSinPowerTimesPowerOfLinearInCosRewriting_holds_off_all_cuts : rubi04_07_07Rule035ExpTimesSinPowerTimesPowerOfLinearInCosRewriting.HoldsOffAllCuts .complex :=
  rubi04_07_07Rule035ExpTimesSinPowerTimesPowerOfLinearInCosRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
