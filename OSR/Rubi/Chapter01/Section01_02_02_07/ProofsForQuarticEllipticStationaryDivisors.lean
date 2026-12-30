module

public import OSR.Rubi.Chapter01.Section01_02_02_07.ProofsForQuarticEllipticRationalWeight
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.VaryingCuts
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Stationary denominators of the two quartic elliptic forms

Both printed formulas use `q = √(B/A)` and a second root. The
second radicand is the written resultant divided by `d e`. Thus on
nonzero scales the remaining complex root tests are automatic; at
zero scales a written result can have no value on a regular source.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample

namespace QuarticEllipticStationary

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 BinaryOperation.add
abbrev mul := Expr.app2 BinaryOperation.mul
abbrev squareExpr (a : Expr) := Expr.pow a (z 2)
abbrev inv (a : Expr) := Expr.pow a (z (-1))
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev numeratorA := v "A"
abbrev numeratorB := v "B"
abbrev resultant (full : Bool) :=
  if full then add (add (mul c (squareExpr d)) (mul (mul (mul (z (-1)) b) d) e)) (mul a (squareExpr e))
  else add (mul c (squareExpr d)) (mul a (squareExpr e))
abbrev disc := add (squareExpr b) (mul (mul (mul (z (-1)) (z 4)) a) c)
abbrev unequal := add (mul c (squareExpr d)) (mul (mul (z (-1)) a) (squareExpr e))
abbrev balanced := add (mul c (squareExpr numeratorA)) (mul (mul (z (-1)) a) (squareExpr numeratorB))
abbrev ne0 (e : Expr) : Condition := .ne e (z 0)
abbrev selectors (full : Bool) : List Condition :=
  (if full then [ne0 disc] else []) ++ [ne0 (resultant full), ne0 unequal,
    .gt (mul c (inv a)) (z 0), .eq balanced (z 0)]

def zeroIntercept {K : Type} [Ring K] (s : String) : K :=
  if s = "d" then 0 else 1

private theorem real_q_near (β : ℝ) (hβ : 0 < 2+β) : ∀ᶠ t : ℝ in 𝓝 1,
    t^2 ≠ 0 ∧ 0 < 1 + β*t^2 + t^4 := by
  have h : ContinuousAt (fun t : ℝ => 1 + β*t^2 + t^4) 1 := by fun_prop
  have hp : 0 < 1 + β*(1 : ℝ)^2 + 1^4 := by linarith
  filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℝ)), h.eventually (lt_mem_nhds hp)] with t ht hq
  exact ⟨pow_ne_zero 2 ht, hq⟩

private theorem complex_q_near (β : ℂ) (hβ : 0 < (2+β).re) : ∀ᶠ t : ℂ in 𝓝 1,
    t^2 ≠ 0 ∧ 1 + β*t^2 + t^4 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun t : ℂ => 1 + β*t^2 + t^4) 1 := by fun_prop
  have hp : 1 + β*(1 : ℂ)^2 + 1^4 ∈ Complex.slitPlane := .inl (by
    have hp : 0 < 2 + β.re := by simpa using hβ
    simp; linarith)
  filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ)), h.eventually
    (Complex.isOpen_slitPlane.mem_nhds hp)] with t ht hq
  exact ⟨pow_ne_zero 2 ht, hq⟩

end QuarticEllipticStationary

open QuarticEllipticStationary

local macro "read_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, selectors, resultant, unequal, balanced, disc, ne0,
    zeroIntercept, a, b, c, d, e, numeratorA, numeratorB, v, z, add, mul, squareExpr, inv,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff])

local macro "read_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, selectors, resultant, unequal, balanced, disc, ne0,
    zeroIntercept, a, b, c, d, e, numeratorA, numeratorB, v, z, add, mul, squareExpr, inv, HasValueOffCuts,
    ConditionHoldsWithPrincipalValues, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PrincipalDomain.complex, PowerExtension.complexWithHeads, PowerExtension.complex, evalWithPowers,
    Expr.variesWith, Expr.varList, Expr.closed, intValue?_eq_some_iff, Function.update, Complex.cpow_natCast,
    Complex.cpow_neg_one, eval_int_two_pow, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles])

/-- The unmodified printed terms with the written parameter tests. -/
def rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:31"
    id := rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.id ++ "AsPrinted"
    conditions := selectors true
    offCutReal := []
    offCutComplex := [] }

noncomputable def rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads : List HeadSemantics := [Heads.ellipticPi]

/-- The printed result has no value at zero intercept, regardless of the reading of its special functions. -/
theorem rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_result_undefined_real (E : HeadInterpretation ℝ) :
    ¬ rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.HoldsOnDomain (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (DefinedWithPowers _ (PowerExtension.realWithHeads E))
      (ConditionHoldsWithPowers _ (PowerExtension.realWithHeads E)) rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.body := by
  let r := rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl (zeroIntercept : String → ℝ) 1 ?_ ?_ ?_
  · read_real [r, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm]
  · filter_upwards [real_q_near 1 (by norm_num)] with t ⟨ht, hq⟩
    simp only [zero_mul, add_zero, one_mul] at hq
    read_real [r, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, ht, hq, hq.le, (Real.sqrt_pos.2 hq).ne']
  · read_real [r, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm]

/-- The same zero inverse is missing over the complex principal-value domain. -/
theorem rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_result_undefined_complex (E : HeadInterpretation ℂ) :
    ¬ rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.HoldsOnDomain (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (HasValueOffCuts _ (PowerExtension.complexWithHeads E) .complex rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.varyingVariables)
      (ConditionHoldsWithPrincipalValues _ (PowerExtension.complexWithHeads E) .complex) rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.body := by
  let r := rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl (zeroIntercept : String → ℂ) 1 ?_ ?_ ?_
  · read_complex [r, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm]
  · filter_upwards [complex_q_near 1 (by norm_num)] with t ⟨ht, hq⟩
    simp only [zero_mul, add_zero, one_mul] at hq
    have hr := mt (complex_sqrt_eq_zero _).1 (Complex.slitPlane_ne_zero hq)
    read_complex [r, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, ht, hq, hr, Complex.slitPlane_ne_zero hq]
  · read_complex [r, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm]

/-- The unmodified printed terms with the written parameter tests. -/
def rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:32"
    id := rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm.id ++ "AsPrinted"
    conditions := selectors false
    offCutReal := []
    offCutComplex := [] }

noncomputable def rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.heads : List HeadSemantics := [Heads.ellipticPi]

/-- The printed result has no value at zero intercept, regardless of the reading of its special functions. -/
theorem rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted_result_undefined_real (E : HeadInterpretation ℝ) :
    ¬ rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.HoldsOnDomain (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (DefinedWithPowers _ (PowerExtension.realWithHeads E))
      (ConditionHoldsWithPowers _ (PowerExtension.realWithHeads E)) rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.body := by
  let r := rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl (zeroIntercept : String → ℝ) 1 ?_ ?_ ?_
  · read_real [r, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm]
  · filter_upwards [real_q_near 0 (by norm_num)] with t ⟨ht, hq⟩
    simp only [zero_mul, add_zero, one_mul] at hq
    read_real [r, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, ht, hq, hq.le, (Real.sqrt_pos.2 hq).ne']
  · read_real [r, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm]

/-- The same zero inverse is missing over the complex principal-value domain. -/
theorem rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted_result_undefined_complex (E : HeadInterpretation ℂ) :
    ¬ rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.HoldsOnDomain (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (HasValueOffCuts _ (PowerExtension.complexWithHeads E) .complex rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.varyingVariables)
      (ConditionHoldsWithPrincipalValues _ (PowerExtension.complexWithHeads E) .complex) rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.body := by
  let r := rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl (zeroIntercept : String → ℂ) 1 ?_ ?_ ?_
  · read_complex [r, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm]
  · filter_upwards [complex_q_near 0 (by norm_num)] with t ⟨ht, hq⟩
    simp only [zero_mul, add_zero, one_mul] at hq
    have hr := mt (complex_sqrt_eq_zero _).1 (Complex.slitPlane_ne_zero hq)
    read_complex [r, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, ht, hq, hr, Complex.slitPlane_ne_zero hq]
  · read_complex [r, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm]

/-- With `d = 0` and all other coefficients equal to one, the written
source is regular at `x = 1` but the result contains a zero inverse. -/
theorem rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads h.1
  exact rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_result_undefined_real E (h.2 E hE)

/-- The zero-intercept witness also refutes the complex principal-value statement. -/
theorem rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads h.1
  exact rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_result_undefined_complex E (h.2 E hE).2.2

/-- A linear rational-weight split covers the regular written source even where the closed form has no value. -/
theorem rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads [rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByConstantWeightSplit, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads (by
    simp [AllHeadsHaveMeaning, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads, Heads.ellipticPi])
  refine ⟨by simp, ?_, ⟨E, (zeroIntercept : String → ℝ), 1, hE, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_real [CoverageReading.real, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm]
  · filter_upwards [real_q_near 1 (by norm_num)] with t ⟨ht, hq⟩
    simp only [zero_mul, add_zero, one_mul] at hq
    read_real [CoverageReading.real, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, ht, hq, hq.le, (Real.sqrt_pos.2 hq).ne']
  · intro E' _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "e")
    · intro env t h he
      refine ⟨?_, ?_⟩
      · intro condition hc
        have hc' : condition = (.eq (v "e") (z 0)) := List.mem_singleton.1 hc
        subst condition
        exact ⟨trivial, trivial, by simpa [v, z, evalWithPowers, FieldInterpretation.real,
          FieldInterpretation.withHeadInterpretation] using he⟩
      · exact h.2
    · intro env t h he
      refine ⟨?_, ?_⟩
      · intro condition hc
        have hc' : condition = (.ne (v "e") (z 0)) := List.mem_singleton.1 hc
        subst condition
        exact ⟨trivial, trivial, by simpa [v, z, evalWithPowers, FieldInterpretation.real,
          FieldInterpretation.withHeadInterpretation] using he⟩
      · exact h.2

/-- A linear rational-weight split covers the regular written source even where the closed form has no value. -/
theorem rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads [rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByConstantWeightSplit, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision] .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads (by
    simp [AllHeadsHaveMeaning, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads, Heads.ellipticPi])
  refine ⟨by simp, ?_, ⟨E, (zeroIntercept : String → ℂ), 1, hE, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [CoverageReading.complex, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm]
  · filter_upwards [complex_q_near 1 (by norm_num)] with t ⟨ht, hq⟩
    simp only [zero_mul, add_zero, one_mul] at hq
    have hr := mt (complex_sqrt_eq_zero _).1 (Complex.slitPlane_ne_zero hq)
    read_complex [CoverageReading.complex, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, ht, hq, hr]
  · intro E' _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "e")
    · intro env t h he
      refine ⟨?_, ?_⟩
      · intro condition hc
        have hc' : condition = (.eq (v "e") (z 0)) := List.mem_singleton.1 hc
        subst condition
        exact ⟨trivial, trivial, by simpa [v, z, evalWithPowers, FieldInterpretation.complex,
          FieldInterpretation.withHeadInterpretation] using he⟩
      · exact h.2
    · intro env t h he
      refine ⟨?_, ?_⟩
      · intro condition hc
        have hc' : condition = (.ne (v "e") (z 0)) := List.mem_singleton.1 hc
        subst condition
        exact ⟨trivial, trivial, by simpa [v, z, evalWithPowers, FieldInterpretation.complex,
          FieldInterpretation.withHeadInterpretation] using he⟩
      · exact h.2

/-- With `d = 0` and all other coefficients equal to one, the written
source is regular at `x = 1` but the result contains a zero inverse. -/
theorem rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.heads h.1
  exact rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted_result_undefined_real E (h.2 E hE)

/-- The zero-intercept witness also refutes the complex principal-value statement. -/
theorem rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.heads h.1
  exact rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted_result_undefined_complex E (h.2 E hE).2.2

/-- A linear rational-weight split covers the regular written source even where the closed form has no value. -/
theorem rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.heads [rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.heads (by
    simp [AllHeadsHaveMeaning, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.heads, Heads.ellipticPi])
  refine ⟨by simp, ?_, ⟨E, (zeroIntercept : String → ℝ), 1, hE, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_real [CoverageReading.real, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm]
  · filter_upwards [real_q_near 0 (by norm_num)] with t ⟨ht, hq⟩
    simp only [zero_mul, add_zero, one_mul] at hq
    read_real [CoverageReading.real, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, ht, hq, hq.le, (Real.sqrt_pos.2 hq).ne']
  · intro E' _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "e")
    · intro env t h he
      refine ⟨?_, ?_⟩
      · intro condition hc
        have hc' : condition = (.eq (v "e") (z 0)) := List.mem_singleton.1 hc
        subst condition
        exact ⟨trivial, trivial, by simpa [v, z, evalWithPowers, FieldInterpretation.real,
          FieldInterpretation.withHeadInterpretation] using he⟩
      · exact h.2
    · intro env t h he
      refine ⟨?_, ?_⟩
      · intro condition hc
        have hc' : condition = (.ne (v "e") (z 0)) := List.mem_singleton.1 hc
        subst condition
        exact ⟨trivial, trivial, by simpa [v, z, evalWithPowers, FieldInterpretation.real,
          FieldInterpretation.withHeadInterpretation] using he⟩
      · exact h.2

/-- A linear rational-weight split covers the regular written source even where the closed form has no value. -/
theorem rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.heads [rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByConstantWeightSplit, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormByRationalWeightDivision] .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.heads (by
    simp [AllHeadsHaveMeaning, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted.heads, Heads.ellipticPi])
  refine ⟨by simp, ?_, ⟨E, (zeroIntercept : String → ℂ), 1, hE, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [CoverageReading.complex, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm]
  · filter_upwards [complex_q_near 0 (by norm_num)] with t ⟨ht, hq⟩
    simp only [zero_mul, add_zero, one_mul] at hq
    have hr := mt (complex_sqrt_eq_zero _).1 (Complex.slitPlane_ne_zero hq)
    read_complex [CoverageReading.complex, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedFormAsPrinted, rubi01_02_02_07UnreleasedRule032QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialClosedForm, ht, hq, hr]
  · intro E' _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "e")
    · intro env t h he
      refine ⟨?_, ?_⟩
      · intro condition hc
        have hc' : condition = (.eq (v "e") (z 0)) := List.mem_singleton.1 hc
        subst condition
        exact ⟨trivial, trivial, by simpa [v, z, evalWithPowers, FieldInterpretation.complex,
          FieldInterpretation.withHeadInterpretation] using he⟩
      · exact h.2
    · intro env t h he
      refine ⟨?_, ?_⟩
      · intro condition hc
        have hc' : condition = (.ne (v "e") (z 0)) := List.mem_singleton.1 hc
        subst condition
        exact ⟨trivial, trivial, by simpa [v, z, evalWithPowers, FieldInterpretation.complex,
          FieldInterpretation.withHeadInterpretation] using he⟩
      · exact h.2

end OSR.Rubi
