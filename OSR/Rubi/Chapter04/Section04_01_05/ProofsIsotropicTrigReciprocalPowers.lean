module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Reciprocal isotropic trig sums at all integer orders -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder : CalculusRule := { rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting with
  id := "integration.rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:21"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .int (.var "n")] }

theorem rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder.conditions rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder.body rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder.result
      rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder, rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, one_mul, neg_mul] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨h0, ⟨k, rfl⟩⟩ := hc
  obtain ⟨hs, hu⟩ := hF
  have h1 : (a * I.cos (c + d * x) + b * I.sin (c + d * x)) *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) = a * b := by
    linear_combination I.sin (c + d * x) * I.cos (c + d * x) * h0 + a * b * L.fn.sq (c + d * x)
  have hSource := L.pow.ne_zero _ _ hu
  have a0 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using h0
    simp [ha, hb] at hSource
  have b0 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using h0
    simp [ha, hb] at hSource
  have h2 := mul_ne_zero a0 b0
  rw [← h1] at h2
  have hv := right_ne_zero_of_mul h2
  have hu := left_ne_zero_of_mul h2
  simp only [L.pow_int_defined_iff_ne_zero, L.powDefined_neg_int_iff_ne_zero, L.pow_int, L.pow_neg_int, ← mul_zpow] at *
  have h3 : (a * b) ^ k = (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k := by rw [← h1, mul_zpow]
  refine ⟨⟨hs, hv⟩, ⟨a0, b0⟩, ?_⟩
  rw [h3]
  have h4 := zpow_ne_zero k hv
  generalize (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k = V at *
  generalize (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k = U at *
  field_simp

theorem rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder_holds_complex : rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder_instance_complex :
    let r := rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder
    let env : String → ℂ := fun s =>
      if s = "b" then Complex.I else if s = "c" then (Real.pi / 4 : ℝ) else if s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder, rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  simp [Complex.mem_slitPlane_iff, Real.sin_pi_div_four, Real.cos_pi_div_four]

def rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder : CalculusRule := { rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting with
  id := "integration.rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:22"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .int (.var "n")] }

theorem rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder.conditions rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder.body rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder.result
      rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder, rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, one_mul, neg_mul] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨h0, ⟨k, rfl⟩⟩ := hc
  obtain ⟨hs, hu⟩ := hF
  have h1 : (a * I.cos (c + d * x) + b * I.sin (c + d * x)) *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) = a * b := by
    linear_combination I.sin (c + d * x) * I.cos (c + d * x) * h0 + a * b * L.fn.sq (c + d * x)
  have hSource := L.pow.ne_zero _ _ hu
  have a0 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using h0
    simp [ha, hb] at hSource
  have b0 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using h0
    simp [ha, hb] at hSource
  have h2 := mul_ne_zero a0 b0
  rw [← h1] at h2
  have hv := right_ne_zero_of_mul h2
  have hu := left_ne_zero_of_mul h2
  simp only [L.pow_int_defined_iff_ne_zero, L.powDefined_neg_int_iff_ne_zero, L.pow_int, L.pow_neg_int, ← mul_zpow] at *
  have h3 : (a * b) ^ k = (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k := by rw [← h1, mul_zpow]
  refine ⟨⟨hs, hv⟩, ⟨a0, b0⟩, ?_⟩
  rw [h3]
  have h4 := zpow_ne_zero k hv
  generalize (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k = V at *
  generalize (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k = U at *
  field_simp

theorem rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder_holds_complex : rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder_instance_complex :
    let r := rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder
    let env : String → ℂ := fun s =>
      if s = "b" then Complex.I else if s = "c" then (Real.pi / 4 : ℝ) else if s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder, rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  simp [Complex.mem_slitPlane_iff, Real.sin_pi_div_four, Real.cos_pi_div_four]

def rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder : CalculusRule := { rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting with
  id := "integration.rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:40"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .int (.var "p")] }

theorem rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder.conditions rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder.body rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder.result
      rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder, rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, one_mul, neg_mul] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨h0, ⟨k, rfl⟩⟩ := hc
  obtain ⟨hs, hu⟩ := hF
  have h1 : (a * I.cos (c + d * x) + b * I.sin (c + d * x)) *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) = a * b := by
    linear_combination I.sin (c + d * x) * I.cos (c + d * x) * h0 + a * b * L.fn.sq (c + d * x)
  have hSource := L.pow.ne_zero _ _ hu
  have a0 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using h0
    simp [ha, hb] at hSource
  have b0 : b ≠ 0 := by
    intro hb
    have ha : a = 0 := by simpa [hb] using h0
    simp [ha, hb] at hSource
  have h2 := mul_ne_zero a0 b0
  rw [← h1] at h2
  have hv := right_ne_zero_of_mul h2
  have hu := left_ne_zero_of_mul h2
  simp only [L.pow_int_defined_iff_ne_zero, L.powDefined_neg_int_iff_ne_zero, L.pow_int, L.pow_neg_int, ← mul_zpow] at *
  have h3 : (a * b) ^ k = (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k *
      (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k := by rw [← h1, mul_zpow]
  refine ⟨⟨hs, hv⟩, ⟨a0, b0⟩, ?_⟩
  rw [h3]
  have h4 := zpow_ne_zero k hv
  generalize (b * I.cos (c + d * x) + a * I.sin (c + d * x)) ^ k = V at *
  generalize (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k = U at *
  field_simp

theorem rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder_holds_complex : rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder_instance_complex :
    let r := rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder
    let env : String → ℂ := fun s =>
      if s = "b" then Complex.I else if s = "c" then (Real.pi / 4 : ℝ) else if s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewritingAtAnyIntegerOrder, rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  simp [Complex.mem_slitPlane_iff, Real.sin_pi_div_four, Real.cos_pi_div_four]

end OSR.Rubi
