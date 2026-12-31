module

public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules014To041
public import OSR.Toolkit.WrittenQuarticEllipticWitness

@[expose] public section
noncomputable section

/-! # The written quartic chart can have no value on its source -/

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.WrittenQuarticEllipticWitness
open scoped OSR.Toolkit.WrittenQuarticEllipticWitness

/-- The written selectors without extra signs of the quartic coefficients. -/
def rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm.id ++ "AsPrinted"
    conditions := tangentTests
    offCutReal := []
    offCutComplex := [] }

noncomputable def rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm.heads

/-- At `(a,b,c,x)=(-1,0,1,2)` the source quartic is positive, but the
written ratio under the square root is negative. -/
theorem rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAsPrinted) rfl (tangentEnv : String → ℝ) 2 ?_ ?_ ?_ (h.2 E hE)
  · read_written_quartic_real [rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm]
  · filter_upwards [real_positive_near (-1) 0 1 2 (by norm_num)] with t ht
    try simp only [neg_mul, one_mul, zero_mul, add_zero] at ht
    read_written_quartic_real [rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm, ht, ht.ne', ht.le, (Real.sqrt_pos.2 ht).ne']
  · have h4 : Real.sqrt (4 : ℝ) = 2 := by
      convert Real.sqrt_sq (show 0 ≤ (2 : ℝ) by norm_num) using 1 <;> norm_num
    read_written_quartic_real [rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedForm, h4]

/-- The written selectors without extra signs of the quartic coefficients. -/
def rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedForm.id ++ "AsPrinted"
    conditions := oppositeTests false
    offCutReal := []
    offCutComplex := [] }

noncomputable def rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedForm.heads

/-- At `(a,b,c,x)=(-1,3,-2,4/5)` the source quartic is positive, but the
second varying root has a negative radicand. -/
theorem rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted) rfl (oppositeEnv : String → ℝ) (4 / 5) ?_ ?_ ?_ (h.2 E hE)
  · read_written_quartic_real [rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedForm]
  · filter_upwards [real_positive_near (-1) 3 (-2) (4 / 5) (by norm_num)] with t ht
    try simp only [neg_mul, one_mul, zero_mul, add_zero] at ht
    read_written_quartic_real [rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedForm, ht, ht.ne', ht.le, (Real.sqrt_pos.2 ht).ne']
  · read_written_quartic_real [rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedForm, Real.sqrt_eq_zero]

/-- The varying normalized root lies on its cut at a regular complex source. -/
theorem rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted) rfl (oppositeEnv : String → ℂ) (4 / 5) ?_ ?_ ?_ (h.2 E hE).2.2
  · read_written_quartic_complex [rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedForm, Complex.slitPlane]
  · filter_upwards [complex_slit_near (-1) 3 (-2) (4 / 5) (by norm_num [Complex.div_re, Complex.normSq_apply])] with t ht
    try simp only [neg_mul, one_mul, zero_mul, add_zero] at ht
    have hr := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero ht)
    read_written_quartic_complex [rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedForm, ht, hr, Complex.slitPlane_ne_zero ht]
  · read_written_quartic_complex [rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedForm, Complex.slitPlane]

/-- The written selectors without extra signs of the quartic coefficients. -/
def rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm.id ++ "AsPrinted"
    conditions := foldedTests false
    offCutReal := []
    offCutComplex := [] }

noncomputable def rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm.heads

/-- At `(a,b,c,x)=(-1,3,-1,1)` the source quartic is positive, but division
by the negative intercept makes the normalized radicand negative. -/
theorem rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAsPrinted) rfl (foldedEnv : String → ℝ) 1 ?_ ?_ ?_ (h.2 E hE)
  · read_written_quartic_real [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm]
  · filter_upwards [real_positive_near (-1) 3 (-1) 1 (by norm_num)] with t ht
    try simp only [neg_mul, one_mul, zero_mul, add_zero] at ht
    read_written_quartic_real [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, ht, ht.ne', ht.le, (Real.sqrt_pos.2 ht).ne']
  · read_written_quartic_real [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, Real.sqrt_eq_zero]

end OSR.Rubi
