module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules001To024AndUnreleasedRule027
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.PowerIdentities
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


/-- #17: keep the divisors of the exponential chart, not the routing tests. -/
def rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_10Rule017LinearPowerOverLinearInTanReduction with
  id := "integration.rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:15"
  conditions := [.ne (.app2 .add (.var "a") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b"))) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors.withImaginaryVariable "ι").conditions
      (rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors.withImaginaryVariable "ι").body (rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors.withImaginaryVariable "ι").result
      (rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors, rubi04_03_10Rule017LinearPowerOverLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, mul_eq_zero, not_or,
    ← sub_eq_add_neg, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "k" = k, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, hA, m0, d0⟩ := hc
  obtain ⟨hP, hT, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + k * I.pi + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + k * I.pi + f * x) rfl
  have c0 := E0.cos (e + k * I.pi + f * x) rfl
  have x0 := E0.exp_mul L (2) (2 * ι * k * I.pi) (2 * ι * (e + f * x)) (by push_cast; ring)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  have A1 : a + ι * b ≠ 0 := hA
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  rw [L.fn.tan_eq, s0, c0] at hW
  have D1 : (a + ι * b) ^ 2 + (a ^ 2 + b ^ 2) * X0 ^ 2 = (a + ι * b) * (X0 ^ 2 + 1) * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹ * ((X0 + X0⁻¹) * 2⁻¹)⁻¹)) := by
    field_simp
    linear_combination (b ^ 2 * X0 ^ 2) * hι
  have D2 : (a + ι * b) ^ 2 + (a ^ 2 + b ^ 2) * X0 ^ 2 ≠ 0 := D1 ▸ mul_ne_zero (mul_ne_zero A1 D0) hW
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, mul_assoc (P.pow (c + d * x) m), mul_assoc (a ^ 2 + b ^ 2), x0]
  simp only [zpow_ofNat]
  refine ⟨⟨hP, D2⟩, ⟨hp, ⟨d0, m0⟩, A1⟩, ?_⟩
  rw [D1]
  generalize hw : a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹ * ((X0 + X0⁻¹) * 2⁻¹)⁻¹) = W at *
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  first
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors.heads rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors.heads]) rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors (by decide)
      (by decide) (rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with head := fun _ _ => Complex.I, headDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then 1 / 2
      else if s ∈ (["a", "c", "d"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  norm_num [rubi04_03_10Rule017LinearPowerOverLinearInTanReductionWithWrittenDivisors, rubi04_03_10Rule017LinearPowerOverLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, Complex.one_mem_slitPlane]


/-- #18: keep the divisors of the exponential chart, not the routing tests. -/
def rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_10Rule018LinearPowerOverLinearInTanReduction with
  id := "integration.rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:16"
  conditions := [.ne (.app2 .add (.var "a") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b"))) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors.withImaginaryVariable "ι").conditions
      (rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors.withImaginaryVariable "ι").body (rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors.withImaginaryVariable "ι").result
      (rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors, rubi04_03_10Rule018LinearPowerOverLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, mul_eq_zero, not_or,
    ← sub_eq_add_neg, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "ι" = ι at *
  obtain ⟨hι, hA, m0, d0⟩ := hc
  obtain ⟨hP, hT, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp (2) (2 * ι * (e + f * x)) (by push_cast; ring)
  have hp := L.pow.defined_of_eq_add_int 1 hP (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  have A1 : a + ι * b ≠ 0 := hA
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  rw [L.fn.tan_eq, s0, c0] at hW
  have D1 : (a + ι * b) ^ 2 + (a ^ 2 + b ^ 2) * X0 ^ 2 = (a + ι * b) * (X0 ^ 2 + 1) * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹ * ((X0 + X0⁻¹) * 2⁻¹)⁻¹)) := by
    field_simp
    linear_combination (b ^ 2 * X0 ^ 2) * hι
  have D2 : (a + ι * b) ^ 2 + (a ^ 2 + b ^ 2) * X0 ^ 2 ≠ 0 := D1 ▸ mul_ne_zero (mul_ne_zero A1 D0) hW
  rw [add_sub_cancel_right]
  rw [L.fn.tan_eq, s0, c0, x0]
  simp only [zpow_ofNat]
  refine ⟨⟨hP, D2⟩, ⟨hp, ⟨d0, m0⟩, A1⟩, ?_⟩
  rw [D1]
  generalize hw : a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹ * ((X0 + X0⁻¹) * 2⁻¹)⁻¹) = W at *
  generalize P.pow (c + d * x) m = Y at *
  field_simp
  first
    | linear_combination Y * key
    | linear_combination -Y * key
    | linear_combination ι * Y * key
    | linear_combination -ι * Y * key
    | grind

theorem rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors.heads rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors.heads]) rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors (by decide)
      (by decide) (rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with head := fun _ _ => Complex.I, headDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then 1 / 2
      else if s ∈ (["a", "c", "d"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  norm_num [rubi04_03_10Rule018LinearPowerOverLinearInTanReductionWithWrittenDivisors, rubi04_03_10Rule018LinearPowerOverLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, Complex.one_mem_slitPlane]


/-- #20: keep the divisors of the exponential chart, not the routing tests. -/
def rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors : CalculusRule := { rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting with
  id := "integration.rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:18"
  conditions := [.ne (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")))) (.int 0)] }

noncomputable def rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors.heads : List HeadSemantics := [Heads.imaginaryUnit]

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors_holds_of_laws (L : InterpretationLaws I P) (H : EulerFormulaLaw I) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors.withImaginaryVariable "ι").conditions
      (rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors.withImaginaryVariable "ι").body (rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors.withImaginaryVariable "ι").result
      (rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors, rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, one_mul, neg_mul, ← sub_eq_add_neg, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "n" = n, env "ι" = ι at *
  obtain ⟨hι, hA⟩ := hc
  obtain ⟨hP, hT, hW⟩ := hF
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp (2) (2 * ι * (e + f * x)) (by push_cast; ring)
  have h0 := L.fn.tan_ne _ hT
  have hW0 := L.pow.ne_zero _ _ hW
  have A2 : a - ι * b ≠ 0 := by simpa [sub_eq_add_neg, neg_mul] using hA
  rw [c0] at h0
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => h0 (by field_simp; linear_combination h)
  have eT : (a + b * I.tan (e + f * x)) * (X0 ^ 2 + 1) = a + ι * b + (a - ι * b) * X0 ^ 2 := by
    rw [L.fn.tan_eq, s0, c0]
    field_simp
    ring
  rw [x0]
  simp only [zpow_ofNat]
  have eD : a ^ 2 + b ^ 2 + (a - ι * b) ^ 2 * X0 ^ 2 = (a - ι * b) * ((a + b * I.tan (e + f * x)) * (X0 ^ 2 + 1)) := by
    rw [eT]
    linear_combination (b ^ 2) * hι
  have D1 := mul_ne_zero A2 (mul_ne_zero hW0 D0)
  have eB : (a - ι * b)⁻¹ - 2 * ι * b * (a ^ 2 + b ^ 2 + (a - ι * b) ^ 2 * X0 ^ 2)⁻¹ = (a + b * I.tan (e + f * x))⁻¹ := by
    rw [eD]
    field_simp
    linear_combination eT
  rw [eB]
  have hn := J.inv _ _ hW
  exact ⟨⟨hP, ⟨A2, eD ▸ D1⟩, hn.1⟩, by rw [hn.2]⟩

end

theorem rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors.heads rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors.heads]) rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors (by decide)
      (by decide) (rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E) (PowerIdentities.complexWithHeads E))⟩

theorem rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors_instance_complex :
    let r := rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with head := fun _ _ => Complex.I, headDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then 1 / 2
      else if s ∈ (["a", "c", "d"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  norm_num [rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewritingWithWrittenDivisors, rubi04_03_10Rule020LinearPowerTimesPowerOfLinearInTanRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, Complex.one_mem_slitPlane]


end OSR.Rubi
