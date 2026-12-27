module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsRules077To085OfCscPower
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction.conditions rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction.body rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReductionCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m,
      env "d" = d, env "n" = n at *
  obtain ⟨_, _, _, _, _, hmn, _, _, _, hb, hf, _, hd, _⟩ := hc
  obtain ⟨⟨hD, hA⟩, _, hB⟩ := hF
  have hs := L.fn.csc_ne _ hD
  have hCot := L.fn.cot_of _ hs
  have hDc := FunctionHasDerivativeAt.cot L.fn hCot rfl
  have hDs := FunctionHasDerivativeAt.csc L.fn hD rfl
  let Z := I.fn .csc (e + f * x)
  let A := a + b * Z
  let B := d * Z
  have hA0 : A ≠ 0 := L.pow.ne_zero _ _ hA
  have hB0 : B ≠ 0 := L.pow.ne_zero _ _ hB
  have hshift (u v : 𝕜) (h : P.powDefined u v) (k : ℤ) :
      P.powDefined u (v + (k : 𝕜)) ∧ P.pow u (v + (k : 𝕜)) = P.pow u v * u ^ k :=
    ⟨(L.powDefined_add_int_iff k).2 h, L.pow.pow_add_int _ _ _ (L.pow.ne_zero _ _ h)⟩
  have ha₁ : P.powDefined A (m + -1 * 1) ∧ P.pow A (m + -1 * 1) = P.pow A m * A⁻¹ := by
    simpa [neg_one_mul, zpow_neg_one] using hshift A m hA (-1)
  have hb₂ : P.powDefined B (n + -1 * 2) ∧ P.pow B (n + -1 * 2) = P.pow B n * (B ^ (2 : ℕ))⁻¹ := by
    simpa [neg_one_mul, zpow_neg, zpow_ofNat] using hshift B n hB (-2)
  have ha₂ : P.powDefined A (m + -1 * 2) ∧ P.pow A (m + -1 * 2) = P.pow A m * (A ^ (2 : ℕ))⁻¹ := by
    simpa [neg_one_mul, zpow_neg, zpow_ofNat] using hshift A m hA (-2)
  have hb₁ : P.powDefined B (n + -1 * 1) ∧ P.pow B (n + -1 * 1) = P.pow B n * B⁻¹ := by
    simpa [neg_one_mul, zpow_neg_one] using hshift B n hB (-1)
  refine ⟨⟨⟨⟨hD, ha₂.1⟩, hD, hb₁.1⟩, hD, hD⟩,
    ⟨⟨⟨⟨⟨hCot, hD, ha₁.1⟩, hD, hb₁.1⟩, mul_ne_zero hf hmn⟩, hmn⟩,
      ⟨⟨fun _ => hDc, fun _ => hDs⟩, fun _ => hDs⟩⟩, ?_⟩
  rw [show m + -1 * 1 + -1 = m + -1 * 2 by ring, show n + -1 * 1 + -1 = n + -1 * 2 by ring]
  rw [show a + b * I.fn .csc (e + f * x) = A from rfl, show d * I.fn .csc (e + f * x) = B from rfl,
    ha₁.2, ha₂.2, hb₁.2, hb₂.2]
  generalize P.pow A m = U, P.pow B n = V
  have hQ := L.fn.cot_sq_eq_csc_sq_sub_one hs
  have hmn' : -1 + m + n ≠ 0 := fun h => hmn (by linear_combination h)
  rw [show m + n + -1 * 1 = -1 + m + n by ring]
  field_simp [hA0, hB0, hf, hmn', hb, hd]
  dsimp [A, B, Z]
  generalize I.fn .csc (e + f * x) = S, I.fn .cot (e + f * x) = Q at hQ ⊢
  ring_nf
  rw [hQ]
  ring


/-- Instance: `a=2, b=d=f=m=1, n=1, e=π/2, x=0`. -/
theorem rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.real

/-- Instance: `a=2, b=d=f=m=1, n=1, e=π/2, x=0`. -/
theorem rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule081PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction.conditions rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction.body rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReductionCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m,
      env "d" = d, env "n" = n at *
  obtain ⟨_, _, _, _, _, hmn, _, _, _, hb, hf, _, hd, _⟩ := hc
  obtain ⟨⟨hD, hA⟩, _, hB⟩ := hF
  have hs := L.fn.csc_ne _ hD
  have hCot := L.fn.cot_of _ hs
  have hDc := FunctionHasDerivativeAt.cot L.fn hCot rfl
  have hDs := FunctionHasDerivativeAt.csc L.fn hD rfl
  let Z := I.fn .csc (e + f * x)
  let A := a + b * Z
  let B := d * Z
  have hA0 : A ≠ 0 := L.pow.ne_zero _ _ hA
  have hB0 : B ≠ 0 := L.pow.ne_zero _ _ hB
  have hshift (u v : 𝕜) (h : P.powDefined u v) (k : ℤ) :
      P.powDefined u (v + (k : 𝕜)) ∧ P.pow u (v + (k : 𝕜)) = P.pow u v * u ^ k :=
    ⟨(L.powDefined_add_int_iff k).2 h, L.pow.pow_add_int _ _ _ (L.pow.ne_zero _ _ h)⟩
  have ha₁ : P.powDefined A (m + -1 * 1) ∧ P.pow A (m + -1 * 1) = P.pow A m * A⁻¹ := by
    simpa [neg_one_mul, zpow_neg_one] using hshift A m hA (-1)
  have hb₂ : P.powDefined B (n + -1 * 2) ∧ P.pow B (n + -1 * 2) = P.pow B n * (B ^ (2 : ℕ))⁻¹ := by
    simpa [neg_one_mul, zpow_neg, zpow_ofNat] using hshift B n hB (-2)
  have hb₃ : P.pow B (n + -1 * 2 + -1) = P.pow B n * (B ^ (3 : ℕ))⁻¹ := by
    rw [show n + -1 * 2 + -1 = n + ((-3 : ℤ) : 𝕜) by push_cast; ring]
    simpa [zpow_neg, zpow_ofNat] using (hshift B n hB (-3)).2
  refine ⟨⟨⟨⟨hD, ha₁.1⟩, hD, hb₂.1⟩, hD, hD⟩,
    ⟨⟨⟨⟨⟨hCot, hD, hA⟩, hD, hb₂.1⟩, mul_ne_zero hf hmn⟩, mul_ne_zero hb hmn⟩,
      ⟨⟨fun _ => hDc, fun _ => hDs⟩, fun _ => hDs⟩⟩, ?_⟩
  rw [show m + -1 = m + -1 * 1 by ring]
  rw [show a + b * I.fn .csc (e + f * x) = A from rfl, show d * I.fn .csc (e + f * x) = B from rfl,
    ha₁.2, hb₂.2, hb₃]
  generalize P.pow A m = U, P.pow B n = V
  have hQ := L.fn.cot_sq_eq_csc_sq_sub_one hs
  have hmn' : -1 + m + n ≠ 0 := fun h => hmn (by linear_combination h)
  rw [show m + n + -1 * 1 = -1 + m + n by ring]
  field_simp [hA0, hB0, hf, hmn', hb, hd]
  dsimp [A, B, Z]
  generalize I.fn .csc (e + f * x) = S, I.fn .cot (e + f * x) = Q at hQ ⊢
  ring_nf
  rw [hQ]
  ring


/-- Instance: `a=2, b=d=f=m=1, n=2, e=π/2, x=0`. -/
theorem rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.real

/-- Instance: `a=2, b=d=f=m=1, n=2, e=π/2, x=0`. -/
theorem rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_01_02Rule082PowerOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
