module

public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules013To024OfArctanhOrArccothOfQuotientOfXBySqrtQuadraticBinomial
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseHyperbolicTangent

@[expose] public section
noncomputable section

/-! # Section 7.3.7, about the statements of its rules: the derivative that rule 20 needs, and the corrected forms of rules 48 and 50

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem artanh_sqrt_quadratic_div_ne_zero_and_hasDerivAt (ρ : String → ℝ) (t:ℝ)
    (gs : ∀ g ∈ Rubi.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.conditions, g.Holds FieldInterpretation.real ρ)
    (h : Defined FieldInterpretation.real (Function.update ρ "x" t) Rubi.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.body) :
    let U := fun w => Real.artanh (Real.sqrt (ρ "a"+ρ "b"*w^2)*(w⁻¹*(ρ "c")⁻¹))
    U t ≠ 0 ∧ HasDerivAt U (ρ "c"*(Real.sqrt (ρ "a"+ρ "b"*t^2))⁻¹) t ∧
      ρ "c" ≠ 0 ∧ Real.sqrt (ρ "a"+ρ "b"*t^2) ≠ 0 := by
  dsimp only
  have hb := gs _ (show Rubi.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.conditions[0]! ∈ Rubi.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.conditions by simp [Rubi.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm])
  norm_num [Rubi.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm,Condition.Holds,Defined,eval,FieldInterpretation.real] at h hb
  have pos : 0 < ρ "a"+ρ "b"*t^2 := by by_contra! hh; grind [Real.sqrt_eq_zero_of_nonpos]
  have ct : ρ "c"*t ≠ 0 := by simp; tauto
  have lo : -1 < sqrtOverCTimesXValue (ρ "a") (ρ "b") (ρ "c") t := by simp [sqrtOverCTimesXValue,sqrtOfAPlusBTimesSquareValue,div_eq_mul_inv]; tauto
  have hi : sqrtOverCTimesXValue (ρ "a") (ρ "b") (ρ "c") t < 1 := by simp [sqrtOverCTimesXValue,sqrtOfAPlusBTimesSquareValue,div_eq_mul_inv]; tauto
  have angle := hasDerivAt_artanh_sqrt_quadratic_div_const_mul (ρ "a") (ρ "b") (ρ "c") t hb pos ct lo hi
  simp only [sqrtOverCTimesXValue,sqrtOfAPlusBTimesSquareValue,div_eq_mul_inv,mul_inv_rev] at angle
  refine ⟨?_,angle,(mul_ne_zero_iff.mp ct).1,(Real.sqrt_pos.mpr pos).ne'⟩
  tauto

end

end OSR.Toolkit
