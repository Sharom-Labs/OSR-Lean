module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules021To024
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def resonantSlope : ℂ := (Real.pi : ℂ) / 2

private def resonantSample (d : ℂ) (s : String) : ℂ :=
  if s = "F" then -Complex.I else if s = "e" then resonantSlope else if s = "d" then d
  else if s = "a" then 0 else 1

private theorem resonant_slope_ne_zero : resonantSlope ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero

private theorem resonant_divisor : Complex.I * resonantSlope + Complex.log (-Complex.I) = 0 := by
  rw [Complex.log_neg_I]
  unfold resonantSlope
  ring

private theorem resonant_cos_regular : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.cos (resonantSlope * v) ≠ 0 :=
  (Complex.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.eventually_ne (by simp)

private theorem resonant_sin_regular : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.sin (resonantSlope + resonantSlope * v) ≠ 0 :=
  (Complex.continuous_sin.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousAt.eventually_ne (by simp [resonantSlope])

local macro "values_at_resonance" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Function.update,
    evalWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, intValue?_eq_some_iff,
    Expr.variesWith, Expr.varList, PrincipalDomain.complex, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, Complex.mem_slitPlane_iff])

/-- The printed divisor vanishes at `F = -i`, `n = b = c = 1`, and `e = π/2`,
although the reciprocal trigonometric base is one at the chosen regular point. -/
theorem rubi04_07_07Rule021ExpTimesSecPowerClosedForm_not_holds_complex :
    ¬ rubi04_07_07Rule021ExpTimesSecPowerClosedForm.HoldsForAllExponentsWithHeads rubi04_07_07Rule021ExpTimesSecPowerClosedForm.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hi := hE Heads.imaginaryUnit (by simp [rubi04_07_07Rule021ExpTimesSecPowerClosedForm.heads]) _ rfl
  have hI : E.head ⟨"nums1", "i"⟩ [] = Complex.I := (hi []).1
  have hD := (h.2 E hE).2.2
  change rubi04_07_07Rule021ExpTimesSecPowerClosedForm.HoldsOnDomain _ _ _ _ rubi04_07_07Rule021ExpTimesSecPowerClosedForm.body at hD
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_07_07Rule021ExpTimesSecPowerClosedForm) rfl
    (resonantSample (-(Real.pi : ℂ))) (0 : ℂ) ?_ ?_ ?_ hD
  · intro c hc
    simp only [rubi04_07_07Rule021ExpTimesSecPowerClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      values_at_resonance [resonantSample, resonant_slope_ne_zero, Complex.I_ne_zero,
        show (-(Complex.I) : ℂ) ≠ 1 by intro h; have hh := congrArg Complex.im h; simp at hh,
        show ∃ j : ℤ, (1 : ℂ) = j from ⟨1, by norm_num⟩,
        show ∃ j : ℤ, (4 : ℂ) = j from ⟨4, by norm_num⟩]
  · filter_upwards [resonant_cos_regular] with v hv
    values_at_resonance [rubi04_07_07Rule021ExpTimesSecPowerClosedForm, resonantSample, ComplexFunctions.sec, FieldInterpretation.fn, FieldInterpretation.fnDefined, hv, Complex.I_ne_zero,
      show ∃ j : ℤ, (1 : ℂ) = j from ⟨1, by norm_num⟩]
  · values_at_resonance [rubi04_07_07Rule021ExpTimesSecPowerClosedForm, resonantSample, hI, resonant_divisor]

/-- The printed divisor vanishes at `F = -i`, `n = b = c = 1`, and `e = π/2`,
although the reciprocal trigonometric base is one at the chosen regular point. -/
theorem rubi04_07_07Rule022ExpTimesSecPowerClosedForm_not_holds_complex :
    ¬ rubi04_07_07Rule022ExpTimesSecPowerClosedForm.HoldsForAllExponentsWithHeads rubi04_07_07Rule022ExpTimesSecPowerClosedForm.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hi := hE Heads.imaginaryUnit (by simp [rubi04_07_07Rule022ExpTimesSecPowerClosedForm.heads]) _ rfl
  have hI : E.head ⟨"nums1", "i"⟩ [] = Complex.I := (hi []).1
  have hD := (h.2 E hE).2.2
  change rubi04_07_07Rule022ExpTimesSecPowerClosedForm.HoldsOnDomain _ _ _ _ rubi04_07_07Rule022ExpTimesSecPowerClosedForm.body at hD
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_07_07Rule022ExpTimesSecPowerClosedForm) rfl
    (resonantSample (0)) (0 : ℂ) ?_ ?_ ?_ hD
  · intro c hc
    simp only [rubi04_07_07Rule022ExpTimesSecPowerClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      values_at_resonance [resonantSample, resonant_slope_ne_zero, Complex.I_ne_zero,
        show (-(Complex.I) : ℂ) ≠ 1 by intro h; have hh := congrArg Complex.im h; simp at hh,
        show ∃ j : ℤ, (1 : ℂ) = j from ⟨1, by norm_num⟩,
        show ∃ j : ℤ, (4 : ℂ) = j from ⟨4, by norm_num⟩]
  · filter_upwards [resonant_cos_regular] with v hv
    values_at_resonance [rubi04_07_07Rule022ExpTimesSecPowerClosedForm, resonantSample, ComplexFunctions.sec, FieldInterpretation.fn, FieldInterpretation.fnDefined, hv, Complex.I_ne_zero,
      show ∃ j : ℤ, (1 : ℂ) = j from ⟨1, by norm_num⟩]
  · values_at_resonance [rubi04_07_07Rule022ExpTimesSecPowerClosedForm, resonantSample, hI, resonant_divisor]

/-- The printed divisor vanishes at `F = -i`, `n = b = c = 1`, and `e = π/2`,
although the reciprocal trigonometric base is one at the chosen regular point. -/
theorem rubi04_07_07Rule023ExpTimesCscPowerClosedForm_not_holds_complex :
    ¬ rubi04_07_07Rule023ExpTimesCscPowerClosedForm.HoldsForAllExponentsWithHeads rubi04_07_07Rule023ExpTimesCscPowerClosedForm.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hi := hE Heads.imaginaryUnit (by simp [rubi04_07_07Rule023ExpTimesCscPowerClosedForm.heads]) _ rfl
  have hI : E.head ⟨"nums1", "i"⟩ [] = Complex.I := (hi []).1
  have hD := (h.2 E hE).2.2
  change rubi04_07_07Rule023ExpTimesCscPowerClosedForm.HoldsOnDomain _ _ _ _ rubi04_07_07Rule023ExpTimesCscPowerClosedForm.body at hD
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_07_07Rule023ExpTimesCscPowerClosedForm) rfl
    (resonantSample (resonantSlope - (Real.pi : ℂ))) (0 : ℂ) ?_ ?_ ?_ hD
  · intro c hc
    simp only [rubi04_07_07Rule023ExpTimesCscPowerClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      values_at_resonance [resonantSample, resonant_slope_ne_zero, Complex.I_ne_zero,
        show (-(Complex.I) : ℂ) ≠ 1 by intro h; have hh := congrArg Complex.im h; simp at hh,
        show ∃ j : ℤ, (1 : ℂ) = j from ⟨1, by norm_num⟩,
        show ∃ j : ℤ, (4 : ℂ) = j from ⟨4, by norm_num⟩]
  · filter_upwards [resonant_sin_regular] with v hv
    values_at_resonance [rubi04_07_07Rule023ExpTimesCscPowerClosedForm, resonantSample, ComplexFunctions.csc, FieldInterpretation.fn, FieldInterpretation.fnDefined, hv, Complex.I_ne_zero,
      show ∃ j : ℤ, (1 : ℂ) = j from ⟨1, by norm_num⟩]
  · values_at_resonance [rubi04_07_07Rule023ExpTimesCscPowerClosedForm, resonantSample, hI, resonant_divisor]

/-- The printed divisor vanishes at `F = -i`, `n = b = c = 1`, and `e = π/2`,
although the reciprocal trigonometric base is one at the chosen regular point. -/
theorem rubi04_07_07Rule024ExpTimesCscPowerClosedForm_not_holds_complex :
    ¬ rubi04_07_07Rule024ExpTimesCscPowerClosedForm.HoldsForAllExponentsWithHeads rubi04_07_07Rule024ExpTimesCscPowerClosedForm.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hi := hE Heads.imaginaryUnit (by simp [rubi04_07_07Rule024ExpTimesCscPowerClosedForm.heads]) _ rfl
  have hI : E.head ⟨"nums1", "i"⟩ [] = Complex.I := (hi []).1
  have hD := (h.2 E hE).2.2
  change rubi04_07_07Rule024ExpTimesCscPowerClosedForm.HoldsOnDomain _ _ _ _ rubi04_07_07Rule024ExpTimesCscPowerClosedForm.body at hD
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_07_07Rule024ExpTimesCscPowerClosedForm) rfl
    (resonantSample (resonantSlope)) (0 : ℂ) ?_ ?_ ?_ hD
  · intro c hc
    simp only [rubi04_07_07Rule024ExpTimesCscPowerClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      values_at_resonance [resonantSample, resonant_slope_ne_zero, Complex.I_ne_zero,
        show (-(Complex.I) : ℂ) ≠ 1 by intro h; have hh := congrArg Complex.im h; simp at hh,
        show ∃ j : ℤ, (1 : ℂ) = j from ⟨1, by norm_num⟩,
        show ∃ j : ℤ, (4 : ℂ) = j from ⟨4, by norm_num⟩]
  · filter_upwards [resonant_sin_regular] with v hv
    values_at_resonance [rubi04_07_07Rule024ExpTimesCscPowerClosedForm, resonantSample, ComplexFunctions.csc, FieldInterpretation.fn, FieldInterpretation.fnDefined, hv, Complex.I_ne_zero,
      show ∃ j : ℤ, (1 : ℂ) = j from ⟨1, by norm_num⟩]
  · values_at_resonance [rubi04_07_07Rule024ExpTimesCscPowerClosedForm, resonantSample, hI, resonant_divisor]

end OSR.Rubi
