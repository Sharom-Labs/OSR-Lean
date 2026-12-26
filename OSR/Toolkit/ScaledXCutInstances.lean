module

public import OSR.Toolkit.ScaledXPowersAcrossCut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section

/-! # Witnesses on the cut of a scaled power

The example tests a genuine cut point (`x = -1`), with the scale `-1`,
order `3`, and `k(m) = 1`. All unspecified polynomial coefficients are `1`.
-/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Filter Topology

def scaledXExampleHeads : HeadInterpretation ℂ :=
  { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

def scaledXExampleEnv (a : String) (trigArg : Option ℂ) (n : String) : ℂ :=
  if n = a then -1 else if n = "m" then 3 else if n = "n2" then 4 else if n = "mn" then -2
  else if n = "j" || n = "k" || n = "n" then 2
  else if n = "c" then (trigArg.map (· - 1)).getD 1 else 1

/-- The sample satisfies the parameter tests and is in the open integrand domain. -/
def ScaledXCutInstance (R : CalculusRule) (a : String) (trigArg : Option ℂ) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation scaledXExampleHeads
  let P := PowerExtension.complexWithHeads scaledXExampleHeads
  let env := scaledXExampleEnv a trigArg
  (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
    ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update env "x" v) R.body

/-- Arithmetic regularity turns pointwise definedness into a neighborhood witness. -/
theorem scaledXCutInstance_of_defined {R : CalculusRule} {a : String} {trigArg : Option ℂ}
    (ha : AnalyticPowerExpression "x" R.body)
    (hc : ∀ c ∈ R.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation scaledXExampleHeads)
      (PowerExtension.complexWithHeads scaledXExampleHeads) (scaledXExampleEnv a trigArg) c)
    (hd : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation scaledXExampleHeads)
      (PowerExtension.complexWithHeads scaledXExampleHeads) (Function.update (scaledXExampleEnv a trigArg) "x" (-1)) R.body) :
    ScaledXCutInstance R a trigArg := ⟨hc, (ha.local_complex _ _ hd).2⟩

macro "scaled_x_conditions" " [" v:Lean.Parser.Tactic.simpLemma "," r:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  norm_num [$v, $r, scaledXIntegralOrder, scaledXLogAlternative, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, scaledXExampleHeads,
    scaledXExampleEnv, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    List.filter, Complex.cpow_neg_one] <;>
  exact ⟨⟨3, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, ⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩⟩)

theorem scaledXSample_sinh_pos : 0 < Real.sinh 2 := Real.sinh_pos_iff.2 (by norm_num)

theorem scaledXSample_cosh_pos : 0 < Real.cosh 2 := Real.cosh_pos _

theorem scaledXSample_sinh_ne : Complex.sinh 2 ≠ 0 := by
  have h : Complex.sinh (2 : ℂ) = (Real.sinh 2 : ℂ) := by exact (Complex.ofReal_sinh 2).symm
  rw [h, Complex.ofReal_ne_zero]
  exact scaledXSample_sinh_pos.ne'

theorem scaledXSample_cosh_ne : Complex.cosh 2 ≠ 0 := by
  have h : Complex.cosh (2 : ℂ) = (Real.cosh 2 : ℂ) := by exact (Complex.ofReal_cosh 2).symm
  rw [h, Complex.ofReal_ne_zero]
  exact scaledXSample_cosh_pos.ne'

theorem scaledXSample_coth_re_pos : 0 < (ComplexFunctions.coth 2).re := by
  have h : (ComplexFunctions.coth 2) = ((Real.cosh 2 / Real.sinh 2 : ℝ) : ℂ) := by
    simp [ComplexFunctions.coth, Complex.ofReal_div, Complex.ofReal_cosh, Complex.ofReal_sinh]
  rw [h, Complex.ofReal_re]
  exact div_pos scaledXSample_cosh_pos scaledXSample_sinh_pos

theorem scaledXSample_csch_re_pos : 0 < (ComplexFunctions.csch 2).re := by
  have h : (ComplexFunctions.csch 2) = ((1 / Real.sinh 2 : ℝ) : ℂ) := by
    simp [ComplexFunctions.csch, Complex.ofReal_div, Complex.ofReal_sinh]
  rw [h, Complex.ofReal_re]
  exact one_div_pos.2 scaledXSample_sinh_pos

theorem scaledXSample_sech_re_pos : 0 < (ComplexFunctions.sech 2).re := by
  have h : (ComplexFunctions.sech 2) = ((1 / Real.cosh 2 : ℝ) : ℂ) := by
    simp [ComplexFunctions.sech, Complex.ofReal_div, Complex.ofReal_cosh]
  rw [h, Complex.ofReal_re]
  exact one_div_pos.2 scaledXSample_cosh_pos

macro "scaled_x_defined" " [" v:Lean.Parser.Tactic.simpLemma "," r:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  norm_num [$v, $r, scaledXExampleHeads, scaledXExampleEnv, Function.update, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, Complex.cpow_ofNat, Complex.cpow_two, Complex.cpow_neg, Complex.cpow_one,
    Complex.mem_slitPlane_iff, Complex.tan, Complex.cot, Complex.sin_pi_div_two, Complex.cos_pi_div_two, scaledXSample_sinh_ne, scaledXSample_cosh_ne] <;>
  (repeat' apply And.intro) <;> first
    | (refine ⟨2, ?_⟩; norm_num; done)
    | (refine ⟨-2, ?_⟩; norm_num; done)
    | (refine ⟨4, ?_⟩; norm_num; done)
    | exact Or.inl (Or.inl (add_pos zero_lt_one scaledXSample_coth_re_pos))
    | exact Or.inl (Or.inl (add_pos zero_lt_one scaledXSample_csch_re_pos))
    | exact Or.inl (Or.inl (add_pos zero_lt_one scaledXSample_sech_re_pos)))

end OSR.Toolkit
