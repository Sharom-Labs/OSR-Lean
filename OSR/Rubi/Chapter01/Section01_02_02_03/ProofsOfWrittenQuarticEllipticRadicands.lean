module

public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
public import OSR.Toolkit.StationaryRadicalWeight
public import OSR.Toolkit.WrittenQuarticEllipticWitness

@[expose] public section
noncomputable section

/-! # The written quartic chart can have no value on its source -/

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.WrittenQuarticEllipticWitness
open scoped OSR.Toolkit.WrittenQuarticEllipticWitness

/-- The written selectors without extra signs of the quartic coefficients. -/
def rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.id ++ "AsPrinted"
    conditions := oppositeTests true
    offCutReal := []
    offCutComplex := [] }

noncomputable def rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads

/-- At `(a,b,c,d,e,x)=(-1,3,-2,-1,2,4/5)` the source quartic is positive
and the weight balance holds, but the second varying root has a negative radicand. -/
theorem rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted) rfl (oppositeEnv : String → ℝ) (4 / 5) ?_ ?_ ?_ (h.2 E hE)
  · read_written_quartic_real [rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedForm]
  · filter_upwards [real_positive_near (-1) 3 (-2) (4 / 5) (by norm_num)] with t ht
    try simp only [neg_mul, one_mul] at ht
    read_written_quartic_real [rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, ht, ht.ne', ht.le, (Real.sqrt_pos.2 ht).ne']
  · read_written_quartic_real [rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, Real.sqrt_eq_zero]

/-- The varying normalized root lies on its cut at a regular complex source. -/
theorem rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted) rfl (oppositeEnv : String → ℂ) (4 / 5) ?_ ?_ ?_ (h.2 E hE).2.2
  · read_written_quartic_complex [rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, Complex.slitPlane]
  · filter_upwards [complex_slit_near (-1) 3 (-2) (4 / 5) (by norm_num [Complex.div_re, Complex.normSq_apply])] with t ht
    try simp only [neg_mul, one_mul] at ht
    have hr := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero ht)
    read_written_quartic_complex [rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, ht, hr, Complex.slitPlane_ne_zero ht]
  · read_written_quartic_complex [rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, Complex.slitPlane]

/-- The written selectors without extra signs of the quartic coefficients. -/
def rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.id ++ "AsPrinted"
    conditions := foldedTests true
    offCutReal := []
    offCutComplex := [] }

noncomputable def rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads

/-- At `(a,b,c,d,e,x)=(-1,3,-1,1,-1,1)` the source quartic is positive
and the weight balance holds, but the normalized radicand is negative. -/
theorem rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted) rfl (foldedEnv : String → ℝ) 1 ?_ ?_ ?_ (h.2 E hE)
  · read_written_quartic_real [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm]
  · filter_upwards [real_positive_near (-1) 3 (-1) 1 (by norm_num)] with t ht
    try simp only [neg_mul, one_mul] at ht
    read_written_quartic_real [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, ht, ht.ne', ht.le, (Real.sqrt_pos.2 ht).ne']
  · read_written_quartic_real [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, Real.sqrt_eq_zero]

/-- Use only the published comparisons in the literal closed form. -/
def rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm with
    id := rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm.id ++ "AsPrinted"
    conditions := ratioTests
    offCutReal := []
    offCutComplex := [] }

noncomputable def rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm.heads

/-- At `(a,b,c,d,e,x)=(0,1,0,1,1,1)` the integrand is defined nearby,
but the written normalization divides by a vanishing constant. -/
theorem rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAsPrinted) rfl (zeroEndsEnv : String → ℝ) 1 ?_ ?_ ?_ (h.2 E hE)
  · read_written_quartic_real [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAsPrinted, rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm]
  · filter_upwards [real_positive_near 0 1 0 1 (by norm_num)] with t ht
    simp only [zero_add, zero_mul, add_zero, one_mul] at ht
    read_written_quartic_real [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAsPrinted, rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm, ht, ht.le, ht.ne', (Real.sqrt_pos.2 ht).ne']
  · read_written_quartic_real [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAsPrinted, rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm]

/-- Use only the published comparisons in the literal closed form. -/
def rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.id ++ "AsPrinted"
    conditions := stationaryTests
    offCutReal := []
    offCutComplex := [] }

noncomputable def rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.heads

/-- At `(a,b,c,d,e,x)=(1,1,0,1,0,0)` the source radicals are positive
nearby, but the normalization divides by the zero square root of `-e/d`. -/
theorem rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted) rfl (zeroSlopeEnv : String → ℝ) 0 ?_ ?_ ?_ (h.2 E hE)
  · read_written_quartic_real [rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm]
  · filter_upwards [real_positive_near 1 1 0 0 (by norm_num)] with t ht
    simp only [zero_add, zero_mul, add_zero, one_mul] at ht
    read_written_quartic_real [rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, ht, ht.le, ht.ne', (Real.sqrt_pos.2 ht).ne']
  · read_written_quartic_real [rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm]

/-- Even on the complex principal reading the zero slope gives a zero scale in
the denominator while the source radicals are nonzero near `x = 0`. -/
theorem rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted) rfl (zeroSlopeEnv : String → ℂ) 0 ?_ ?_ ?_ (h.2 E hE).2.2
  · read_written_quartic_complex [rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, Complex.slitPlane]
  · filter_upwards [complex_slit_near 1 1 0 0 (by norm_num)] with t ht
    simp only [zero_add, zero_mul, add_zero, one_mul] at ht
    have hs := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero ht)
    read_written_quartic_complex [rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, ht, hs, Complex.slitPlane_ne_zero ht]
  · read_written_quartic_complex [rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, Complex.slitPlane, complex_sqrt_eq_zero]

/-- Use only the published comparisons in the literal closed form. -/
def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm with
    id := rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm.id ++ "AsPrinted"
    conditions := stationaryTests
    offCutReal := []
    offCutComplex := [] }

noncomputable def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm.heads

/-- At `(a,b,c,d,e,x)=(1,1,0,1,0,0)` the source radicals are positive
nearby, but the normalization divides by the zero square root of `-e/d`. -/
theorem rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAsPrinted) rfl (zeroSlopeEnv : String → ℝ) 0 ?_ ?_ ?_ (h.2 E hE)
  · read_written_quartic_real [rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAsPrinted, rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm]
  · filter_upwards [real_positive_near 1 1 0 0 (by norm_num)] with t ht
    simp only [zero_add, zero_mul, add_zero, one_mul] at ht
    read_written_quartic_real [rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAsPrinted, rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm, ht, ht.le, ht.ne', (Real.sqrt_pos.2 ht).ne']
  · read_written_quartic_real [rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAsPrinted, rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm]

abbrev stationaryQuartic : Expr := add
  (add a (mul b (square (v "x")))) (mul c (.pow (v "x") (z 4)))

/-- Pull the stationary square root out, leaving the original quartic radical. -/
def rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtZeroBinomialSlope : CalculusRule :=
  StationaryRadicalWeight.chart rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm (rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.id ++ "AtZeroBinomialSlope") stationaryQuartic true

theorem rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtZeroBinomialSlope_holds_real :
    rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtZeroBinomialSlope.HoldsForAllExponents .real :=
  StationaryRadicalWeight.chart_holds_real rfl rfl

theorem rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtZeroBinomialSlope_holds_complex :
    rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtZeroBinomialSlope.HoldsForAllExponents .complex :=
  StationaryRadicalWeight.chart_holds_complex rfl rfl (by decide)

/-- Pull the stationary square root out, leaving the original quartic radical. -/
def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtZeroBinomialSlope : CalculusRule :=
  StationaryRadicalWeight.chart rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm (rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm.id ++ "AtZeroBinomialSlope") stationaryQuartic false

theorem rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtZeroBinomialSlope_holds_real :
    rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtZeroBinomialSlope.HoldsForAllExponents .real :=
  StationaryRadicalWeight.chart_holds_real rfl rfl

theorem rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtZeroBinomialSlope_holds_complex :
    rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtZeroBinomialSlope.HoldsForAllExponents .complex :=
  StationaryRadicalWeight.chart_holds_complex rfl rfl (by decide)

end OSR.Rubi
