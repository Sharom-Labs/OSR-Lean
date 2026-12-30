module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules005To076
import Mathlib.NumberTheory.Real.Irrational
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.RealRule
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Reciprocal substitution without splitting the real monomial weight -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private def negativeScaleSample (s : String) : ℝ :=
  if s = "e" ∨ s = "n" then -1 else if s = "m" then √2 else if s = "a" then 2 else 1

private theorem negative_scale_shift_not_integer : ¬ ∃ k : ℤ, √(2 : ℝ) + 2 = k := by
  rintro ⟨k, hk⟩
  apply irrational_sqrt_two
  refine ⟨(k : ℚ) - 2, ?_⟩
  push_cast
  linarith

def rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAsPrinted : CalculusRule :=
  { rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitution with
    id := "integration.rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAsPrinted"
    conditions := rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions.take 5 }

def rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAsPrinted.heads : List HeadSemantics := []

/-- The written reciprocal sends `x = -1` to a negative base at irrational order. -/
theorem rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAsPrinted_not_holds_real : ¬ rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAsPrinted.heads .real := by
  intro h
  let r := rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAsPrinted
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl negativeScaleSample (-1 : ℝ) ?_ ?_
    (r.integrals.head (by decide)) (List.head_mem _) ?_ (h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAsPrinted.heads]))
  · intro c hc
    simp only [r, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAsPrinted, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitution, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, negativeScaleSample, intValue?_eq_some_iff, FieldInterpretation.real]
    exact fun q hq => irrational_sqrt_two ⟨q, hq.symm⟩
  · filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with v hv
    have h1 : ∃ k : ℤ, (1 : ℝ) = k := ⟨1, by norm_num⟩
    have hn : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩
    real_defined [r, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAsPrinted, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitution, Function.update, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, negativeScaleSample, hv.ne, hv, h1, hn]
    exact .inl (by have := Real.neg_one_le_sin (1 + v ^ (-1 : ℝ)); linarith)
  · real_defined [r, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAsPrinted, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitution, Function.update, negativeScaleSample, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, negative_scale_shift_not_integer]

def rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAsPrinted : CalculusRule :=
  { rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitution with
    id := "integration.rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAsPrinted"
    conditions := rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.conditions.take 5 }

def rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAsPrinted.heads : List HeadSemantics := []

/-- The written reciprocal sends `x = -1` to a negative base at irrational order. -/
theorem rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAsPrinted_not_holds_real : ¬ rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAsPrinted.heads .real := by
  intro h
  let r := rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAsPrinted
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl negativeScaleSample (-1 : ℝ) ?_ ?_
    (r.integrals.head (by decide)) (List.head_mem _) ?_ (h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAsPrinted.heads]))
  · intro c hc
    simp only [r, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAsPrinted, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitution, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, negativeScaleSample, intValue?_eq_some_iff, FieldInterpretation.real]
    exact fun q hq => irrational_sqrt_two ⟨q, hq.symm⟩
  · filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with v hv
    have h1 : ∃ k : ℤ, (1 : ℝ) = k := ⟨1, by norm_num⟩
    have hn : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩
    real_defined [r, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAsPrinted, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitution, Function.update, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, negativeScaleSample, hv.ne, hv, h1, hn]
    exact .inl (by have := Real.neg_one_le_cos (1 + v ^ (-1 : ℝ)); linarith)
  · real_defined [r, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAsPrinted, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitution, Function.update, negativeScaleSample, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, negative_scale_shift_not_integer]

/-- Transport both the scaled monomial and the phase intact, multiplying by the Jacobian. -/
def reciprocalWithUnsplitWeight (r : CalculusRule) : CalculusRule :=
  { r with
    id := r.id ++ "WithUnsplitWeight"
    conditions := []
    result := .app2 .mul (.int (-1)) (.var "I1")
    integrals := [("I1", .app2 .mul (r.body.subst [("x", .pow (.var "x") (.int (-1)))])
      (.pow (.pow (.var "x") (.int 2)) (.int (-1))))] }

def rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithUnsplitWeight : CalculusRule := reciprocalWithUnsplitWeight rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitution

theorem rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithUnsplitWeight_holds_real : rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithUnsplitWeight.HoldsForAllExponents .real := by
  refine substitutionHoldsForAllExponents_of_constant_factor (by decide) (fun env _ => ?_)
  refine ⟨-1, fun v => v⁻¹, fun v hF => ?_⟩
  real_defined [rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithUnsplitWeight, reciprocalWithUnsplitWeight, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitution, Expr.subst,
    Function.update, Real.rpow_two] at hF
  have hv : v ≠ 0 := hF.2.1.elim ne_of_gt And.left
  real_defined [rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithUnsplitWeight, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitution, reciprocalWithUnsplitWeight, Expr.subst, Substitution.apply, Substitution.find?, Function.update,
    hv, Real.rpow_two, pow_ne_zero 2 hv, inv_ne_zero hv]
  refine ⟨by simpa [hv] using hF, -(v ^ 2)⁻¹, RealRule.hasStrictDerivAt_inv hv, neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  field_simp

def rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithUnsplitWeight : CalculusRule := reciprocalWithUnsplitWeight rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitution

theorem rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithUnsplitWeight_holds_real : rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithUnsplitWeight.HoldsForAllExponents .real := by
  refine substitutionHoldsForAllExponents_of_constant_factor (by decide) (fun env _ => ?_)
  refine ⟨-1, fun v => v⁻¹, fun v hF => ?_⟩
  real_defined [rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithUnsplitWeight, reciprocalWithUnsplitWeight, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitution, Expr.subst,
    Function.update, Real.rpow_two] at hF
  have hv : v ≠ 0 := hF.2.1.elim ne_of_gt And.left
  real_defined [rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithUnsplitWeight, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitution, reciprocalWithUnsplitWeight, Expr.subst, Substitution.apply, Substitution.find?, Function.update,
    hv, Real.rpow_two, pow_ne_zero 2 hv, inv_ne_zero hv]
  refine ⟨by simpa [hv] using hF, -(v ^ 2)⁻¹, RealRule.hasStrictDerivAt_inv hv, neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  field_simp

end OSR.Rubi
