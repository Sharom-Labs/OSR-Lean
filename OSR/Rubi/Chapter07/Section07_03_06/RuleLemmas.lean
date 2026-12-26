module

public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules041To047OfExpOfArctanhOfLinear
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 7.3.6, about the statements of its rules: rule 47 and its remaining integral are defined at different points

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus Filter Topology

theorem arccoth_rewriting_integral_undefined_of_integrand_defined (env : String → ℝ) (x : ℝ)
    (h : Defined .real (Function.update env "x" x) Rubi.rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting.body) :
    ¬ Defined .real (Function.update env "x" x) Rubi.rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting.integrals[0]!.2 := by
  intro hr
  simp [Rubi.rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting,Defined,eval,FieldInterpretation.real,intValue_real_neg_one] at h hr
  let z := env "a"*x
  have hn : z ≠ 0 := mul_ne_zero h.1.1 h.1.2
  have hl : -1 < z⁻¹ := by simpa [z] using h.2.1
  have hu : z⁻¹ < 1 := by simpa [z] using h.2.2
  obtain ⟨hl',hu'⟩ := hr
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have hh := (lt_div_iff_of_neg hneg).mp (show -1 < 1/z by simpa using hl)
    change -1 < z at hl'
    linarith
  · have hh := (div_lt_iff₀ hpos).mp (show 1/z < 1 by simpa using hu)
    change z < 1 at hu'
    linarith

end

end OSR.Toolkit
