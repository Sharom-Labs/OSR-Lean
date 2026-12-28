module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules009To032
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialForm
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep the domain of the displayed formula without the order selectors. -/
def rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors : CalculusRule := { rubi04_01_10Rule012LinearPowerTimesSinExpansion with
  id := "integration.rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:12"
  conditions := [] }

noncomputable def rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors.withImaginaryVariable "ι").conditions
      (rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors.withImaginaryVariable "ι").body (rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors.withImaginaryVariable "ι").result
      (rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors, rubi04_01_10Rule012LinearPowerTimesSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "k" = k, env "f" = f, env "ι" = ι at *
  have hι := hc
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + k * I.pi + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + k * I.pi + f * x) rfl
  have c0 := E0.cos (e + k * I.pi + f * x) rfl
  have x0 := E0.exp_mul L (-1) (-(ι * k * I.pi)) (-(ι * (e + f * x))) (by push_cast; ring)
  have x1 := E0.exp_mul L (1) (ι * k * I.pi) (ι * (e + f * x)) (by push_cast; ring)
  refine ⟨hF, ?_⟩
  rw [s0, mul_assoc (P.pow (c + d * x) m), mul_assoc (P.pow (c + d * x) m), x0, x1]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  ring

theorem rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors.heads rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors.heads]) rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors (by decide)
      (by decide) (rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors_instance_complex :
    let r := rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with head := fun _ _ => Complex.I, headDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "a" then 2 else if s ∈ (["b", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_10Rule012LinearPowerTimesSinExpansionWithoutSelectors, rubi04_01_10Rule012LinearPowerTimesSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.one_mem_slitPlane, Complex.ofReal_mem_slitPlane, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedArgumentsWithPowers, K.pow_two]

/-- Keep the domain of the displayed formula without the order selectors. -/
def rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors : CalculusRule := { rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting with
  id := "integration.rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:27"
  conditions := [] }

noncomputable def rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors.withImaginaryVariable "ι").conditions
      (rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors.withImaginaryVariable "ι").body (rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors.withImaginaryVariable "ι").result
      (rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors, rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "fz" = fz, env "ι" = ι at *
  have hι := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + f * (0 + fz * ι) * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * (0 + fz * ι) * x) rfl
  have c0 := E0.cos (e + f * (0 + fz * ι) * x) rfl
  have x0 := E0.exp (-1) (-(ι * e) + f * fz * x) (by push_cast; linear_combination (f*fz*x) * hι)
  have x1 := E0.exp (-2) (2 * (-(ι * e) + f * fz * x)) (by push_cast; linear_combination (2*f*fz*x) * hι)
  rw [s0] at hW ⊢
  rw [x0, x1]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  have D : -(ι * b) + 2 * a * X0⁻¹ + ι * b * (X0 ^ 2)⁻¹ = 2 * X0⁻¹ * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹)) := by field_simp; ring
  rw [D]
  generalize a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹) = W at *
  refine ⟨⟨hP, mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero X00)) hW⟩, ?_⟩
  field_simp

theorem rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors.heads rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors.heads]) rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors (by decide)
      (by decide) (rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors_instance_complex :
    let r := rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with head := fun _ _ => Complex.I, headDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "a" then 2 else if s ∈ (["b", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingWithoutSelectors, rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.one_mem_slitPlane, Complex.ofReal_mem_slitPlane, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedArgumentsWithPowers, K.pow_two]

/-- Keep the domain of the displayed formula without the order selectors. -/
def rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors : CalculusRule := { rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting with
  id := "integration.rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:28"
  conditions := [] }

noncomputable def rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors.withImaginaryVariable "ι").conditions
      (rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors.withImaginaryVariable "ι").body (rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors.withImaginaryVariable "ι").result
      (rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors.withImaginaryVariable "ι")) rfl (by decide)
    fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors, rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "ι" = ι at *
  have hι := hc
  obtain ⟨hP, hW⟩ := hF
  have ι0 : ι ≠ 0 := by rintro rfl; norm_num at hι
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I ι (e + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H hι _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp (1) (ι * (e + f * x)) (by push_cast; ring)
  have x1 := E0.exp (2) (2 * ι * (e + f * x)) (by push_cast; ring)
  rw [s0] at hW ⊢
  rw [x0, x1]
  simp only [zpow_neg, zpow_one, zpow_ofNat, Int.reduceNeg, pow_one]
  have D : ι * b + 2 * a * X0 - ι * b * X0 ^ 2 = 2 * X0 * (a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹)) := by field_simp; ring
  rw [D]
  generalize a + b * (-ι * (X0 - X0⁻¹) * 2⁻¹) = W at *
  refine ⟨⟨hP, mul_ne_zero (mul_ne_zero two_ne_zero X00) hW⟩, ?_⟩
  field_simp

theorem rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors.heads rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors.heads]) rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors (by decide)
      (by decide) (rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

theorem rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors_instance_complex :
    let r := rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with head := fun _ _ => Complex.I, headDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "a" then 2 else if s ∈ (["b", "c", "d", "f"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingWithoutSelectors, rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.one_mem_slitPlane, Complex.ofReal_mem_slitPlane, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedArgumentsWithPowers, K.pow_two]

end OSR.Rubi
