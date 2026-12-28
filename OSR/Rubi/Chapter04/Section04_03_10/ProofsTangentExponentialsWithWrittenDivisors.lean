module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules001To024AndUnreleasedRule027
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialForm
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.3.10: reductions through a complex exponential, over ℂ -/

noncomputable section

namespace OSR.Rubi


open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}


/-- #1: keep the divisors of the exponential chart, not the routing tests. -/
def rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_10Rule001LinearPowerTimesTanReduction with
  id := "integration.rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:1"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").conditions
      (rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").body (rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").result
      (rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors, rubi04_03_10Rule001LinearPowerTimesTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, mul_eq_zero, not_or,
    one_mul, neg_mul, ← sub_eq_add_neg, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "k" = k, env "f" = f, env "fz" = fz, env "ι" = ι at *
  obtain ⟨hι, m0, d0⟩ := hc
  obtain ⟨hP, hT⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + k * I.pi + f * (0 + fz * ι) * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + k * I.pi + f * (0 + fz * ι) * x) rfl
  have c0 := E0.cos (e + k * I.pi + f * (0 + fz * ι) * x) rfl
  have x0 := E0.exp_mul L (-2) (-(2 * ι * k * I.pi)) (2 * (-(ι * e) + f * fz * x)) (by push_cast; linear_combination (2*f*fz*x) * hι)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have D1 : 1 + X0 ^ 2 ≠ 0 := by rwa [add_comm]
  have D2 : 1 + (X0 ^ 2)⁻¹ ≠ 0 := by
    have : 1 + (X0 ^ 2)⁻¹ = (X0 ^ 2 + 1) * (X0 ^ 2)⁻¹ := by field_simp
    rw [this]; exact mul_ne_zero D0 (inv_ne_zero (pow_ne_zero 2 X00))
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, mul_assoc (P.pow (c + d * x) m), x0]
  simp only [zpow_neg, zpow_ofNat, Int.reduceNeg]
  refine ⟨⟨hP, D2⟩, ⟨hp, d0, m0⟩, ?_⟩
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  ring1

theorem rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors.heads rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors.heads]) rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors (by decide)
      (by decide) (rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with head := fun _ _ => Complex.I, headDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then 1 / 2
      else if s ∈ (["a", "c", "d"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  norm_num [rubi04_03_10Rule001LinearPowerTimesTanReductionWithWrittenDivisors, rubi04_03_10Rule001LinearPowerTimesTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, Complex.one_mem_slitPlane]


/-- #2: keep the divisors of the exponential chart, not the routing tests. -/
def rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_10Rule002LinearPowerTimesTanReduction with
  id := "integration.rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:2"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").conditions
      (rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").body (rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").result
      (rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors, rubi04_03_10Rule002LinearPowerTimesTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, mul_eq_zero, not_or,
    one_mul, neg_mul, ← sub_eq_add_neg, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "k" = k, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, m0, d0⟩ := hc
  obtain ⟨hP, hT⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + k * I.pi + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + k * I.pi + f * x) rfl
  have c0 := E0.cos (e + k * I.pi + f * x) rfl
  have x0 := E0.exp_mul L (2) (2 * ι * k * I.pi) (2 * ι * (e + f * x)) (by push_cast; ring)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have D1 : 1 + X0 ^ 2 ≠ 0 := by rwa [add_comm]
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, mul_assoc (P.pow (c + d * x) m), x0]
  simp only [zpow_ofNat]
  refine ⟨⟨hP, D1⟩, ⟨hp, d0, m0⟩, ?_⟩
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  ring1

theorem rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors.heads rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors.heads]) rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors (by decide)
      (by decide) (rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with head := fun _ _ => Complex.I, headDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then 1 / 2
      else if s ∈ (["a", "c", "d"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  norm_num [rubi04_03_10Rule002LinearPowerTimesTanReductionWithWrittenDivisors, rubi04_03_10Rule002LinearPowerTimesTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, Complex.one_mem_slitPlane]


/-- #3: keep the divisors of the exponential chart, not the routing tests. -/
def rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_10Rule003LinearPowerTimesTanReduction with
  id := "integration.rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:3"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").conditions
      (rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").body (rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").result
      (rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors, rubi04_03_10Rule003LinearPowerTimesTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, mul_eq_zero, not_or,
    one_mul, neg_mul, ← sub_eq_add_neg, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "fz" = fz, env "ι" = ι at *
  obtain ⟨hι, m0, d0⟩ := hc
  obtain ⟨hP, hT⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + f * (0 + fz * ι) * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * (0 + fz * ι) * x) rfl
  have c0 := E0.cos (e + f * (0 + fz * ι) * x) rfl
  have x0 := E0.exp (-2) (2 * (-(ι * e) + f * fz * x)) (by push_cast; linear_combination (2*f*fz*x) * hι)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have D1 : 1 + X0 ^ 2 ≠ 0 := by rwa [add_comm]
  have D2 : 1 + (X0 ^ 2)⁻¹ ≠ 0 := by
    have : 1 + (X0 ^ 2)⁻¹ = (X0 ^ 2 + 1) * (X0 ^ 2)⁻¹ := by field_simp
    rw [this]; exact mul_ne_zero D0 (inv_ne_zero (pow_ne_zero 2 X00))
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, x0]
  simp only [zpow_neg, zpow_ofNat, Int.reduceNeg]
  refine ⟨⟨hP, D2⟩, ⟨hp, d0, m0⟩, ?_⟩
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  ring1

theorem rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors.heads rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors.heads]) rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors (by decide)
      (by decide) (rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with head := fun _ _ => Complex.I, headDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then 1 / 2
      else if s ∈ (["a", "c", "d"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  norm_num [rubi04_03_10Rule003LinearPowerTimesTanReductionWithWrittenDivisors, rubi04_03_10Rule003LinearPowerTimesTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, Complex.one_mem_slitPlane]


/-- #4: keep the divisors of the exponential chart, not the routing tests. -/
def rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_10Rule004LinearPowerTimesTanReduction with
  id := "integration.rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:4"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").conditions
      (rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").body (rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").result
      (rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors, rubi04_03_10Rule004LinearPowerTimesTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, mul_eq_zero, not_or,
    one_mul, neg_mul, ← sub_eq_add_neg, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, m0, d0⟩ := hc
  obtain ⟨hP, hT⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp (2) (2 * ι * (e + f * x)) (by push_cast; ring)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have D1 : 1 + X0 ^ 2 ≠ 0 := by rwa [add_comm]
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, x0]
  simp only [zpow_ofNat]
  refine ⟨⟨hP, D1⟩, ⟨hp, d0, m0⟩, ?_⟩
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  ring1

theorem rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors.heads rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors.heads]) rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors (by decide)
      (by decide) (rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with head := fun _ _ => Complex.I, headDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then 1 / 2
      else if s ∈ (["a", "c", "d"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  norm_num [rubi04_03_10Rule004LinearPowerTimesTanReductionWithWrittenDivisors, rubi04_03_10Rule004LinearPowerTimesTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, Complex.one_mem_slitPlane]


end OSR.Rubi
