module

public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRule094
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Rationalize the affine numerator without selecting elliptic roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem sqrt_four_real : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)

private theorem complex_sqrt_sixteen : OSR.ComplexFunctions.sqrt (16 : ℂ) = 4 := by
  have h : Real.sqrt 16 = 4 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  simpa [h] using OSR.Toolkit.complex_sqrt_ofReal (r := 16) (by norm_num)

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])



/-- The written pattern has no determinant, slope, or intercept selectors. -/
def rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors : CalculusRule :=
  { rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm with
    id := rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm.id ++ "AsPrintedOnWrittenSelectors"
    conditions := []
    offCutComplex := [] }

noncomputable def rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors.heads : List HeadSemantics := rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm.heads

/-- Both source affines are one and the quadratic is three at `x=2`, but
at the same point the written normalization has a zero divisor. -/
theorem rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors_not_holds_complex :
    ¬ rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "a" then -1 else if s = "d" then -1 else if s = "f" then -1 else 1
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have hz : ¬ r.HoldsOnDomain I P (HasValueOffCuts I P .complex r.varyingVariables) (ConditionHoldsWithPrincipalValues I P .complex) r.body := by
    refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 2 ?_ ?_ ?_
    · complex_defined [r, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm, env, I, P, DefinedWithPowers, ConditionHoldsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    · have hL : ∀ᶠ v in 𝓝 (2 : ℂ), -1 + v ∈ Complex.slitPlane :=
        (show ContinuousAt (fun v : ℂ => -1 + v) 2 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
      have hQ : ∀ᶠ v in 𝓝 (2 : ℂ), -1 + v ^ 2 ∈ Complex.slitPlane :=
        (show ContinuousAt (fun v : ℂ => -1 + v ^ 2) 2 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
      filter_upwards [hL, hQ] with v hL hQ
      complex_defined [r, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm, env, I, P, DefinedWithPowers, ConditionHoldsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, intValue?_eq_some_iff, hL, hQ, complex_sqrt_eq_zero, Complex.slitPlane_ne_zero hL, Complex.slitPlane_ne_zero hQ]
    · complex_defined [r, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm, env, I, P, DefinedWithPowers, ConditionHoldsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, List.head!, List.lookup, substitutedValueAtWithPowers, complex_sqrt_four, sqrt_four_real, complex_sqrt_eq_zero, complex_sqrt_sixteen]
  exact hz (by simpa only [r, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm, undefinedOnBranchCutsOf, undefinedAtZerosOf] using (h.2 E hE).2.2)


namespace AffineEllipticWithoutDeterminants

abbrev v := Expr.var
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev root (e : Expr) := Expr.app2 .root e (.int 2)
abbrev d0 : Condition := .eq (v "d") (.int 0)
abbrev e0 : Condition := .eq (v "e") (.int 0)
abbrev numeratorBase := add (v "d") (mul (v "e") (v "x"))
abbrev affineBase := add (v "f") (mul (v "g") (v "x"))
abbrev quadraticBase := add (v "a") (mul (v "c") ((v "x").pow (.int 2)))
abbrev residualExpr := (mul (mul (root numeratorBase) (root affineBase)) (root quadraticBase)).pow (.int (-1))

end AffineEllipticWithoutDeterminants

open AffineEllipticWithoutDeterminants

/-- Multiplying by the same principal root introduces no new cut. The affine
numerator of the rationalized fraction splits between two residual primitives. -/
def rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormByRationalizingNumerator : CalculusRule :=
  { rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors with
    id := rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm.id ++ "ByRationalizingNumerator"
    conditions := [.or (.ne (v "d") (.int 0)) (.ne (v "e") (.int 0))]
    shape := .antiderivRec
    result := add (mul (v "d") (v "I1")) (mul (v "e") (v "I2"))
    integrals := [("I1", residualExpr), ("I2", mul (v "x") residualExpr)] }

def rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormByRationalizingNumerator.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormByRationalizingNumerator_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormByRationalizingNumerator.heads rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormByRationalizingNumerator .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads (by decide)
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormByRationalizingNumerator.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  simp only [rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormByRationalizingNumerator, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm, residualExpr, numeratorBase, affineBase, quadraticBase, v] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at hc hF ⊢
  have hD0 := ((InterpretationLawsNearPoint.complexWithHeads E).eventually_linear_radicand_ne_zero
    (hF.mono fun _ h => h.1) hc).self_of_nhds.2.2
  obtain ⟨hD, ⟨hF, hQ⟩, hDen⟩ := hF.self_of_nhds
  have hR0 := L.root_ne_zero hD hD0
  have hSq := L.root_sq _ hD
  refine ⟨fun _ => 0, fun _ => d, fun _ => e, 0, fun _ _ _ => by simp,
    hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · exact ⟨⟨⟨hD, hF⟩, hQ⟩, by rw [mul_assoc]; exact mul_ne_zero hR0 hDen⟩
  · exact ⟨⟨⟨hD, hF⟩, hQ⟩, by rw [mul_assoc]; exact mul_ne_zero hR0 hDen⟩
  · generalize (FieldInterpretation.complex.withHeadInterpretation E).root (d + e*t) 2 = R at hSq hR0 ⊢
    generalize hU : (FieldInterpretation.complex.withHeadInterpretation E).root (f + g*t) 2 *
      (FieldInterpretation.complex.withHeadInterpretation E).root (a + c*t^2) 2 = U at hDen ⊢
    rw [zero_add, ← mul_assoc, ← add_mul, mul_assoc R, ← hSq]
    field_simp [mul_comm (t^2) c, hDen, hR0]
    rw [mul_comm (t^2) c, hU, div_self hDen]


/-- A constant zero numerator has the zero primitive at every regular source point. -/
def rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithZeroNumerator : CalculusRule :=
  { rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors with
    id := rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm.id ++ "WithZeroNumerator"
    conditions := [d0, e0]
    result := .int 0 }

def rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithZeroNumerator.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithZeroNumerator_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithZeroNumerator.heads rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithZeroNumerator .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads (by decide)
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithZeroNumerator.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t _ => ?_
  simp only [rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithZeroNumerator, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm, d0, e0, v] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun _ => 0, 0, hasDerivAt_const _ _, ?_, .of_forall fun _ => rfl⟩
  simp [hc.1, hc.2, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    ComplexFunctions.sqrt]

/-- The two charts cover the written source, including the identically zero numerator. -/
theorem rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors.heads [rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormByRationalizingNumerator, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithZeroNumerator] .complex := by
  have hm : AllHeadsHaveMeaning HeadSemantics.complex rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors.heads := by
    simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors.heads, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm.heads, Heads.ellipticPi]
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hm
  let r := rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "a" then -1 else if s = "d" then -1 else if s = "f" then -1 else 1
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  refine ⟨by simp, ?_, ⟨E, env, 2, hE, by simp [r, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors], ?_⟩, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.complex]
    have hL : ∀ᶠ v in 𝓝 (2 : ℂ), -1 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => -1 + v) 2 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have hQ : ∀ᶠ v in 𝓝 (2 : ℂ), -1 + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => -1 + v ^ 2) 2 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hL, hQ] with v hL hQ
    complex_defined [r, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormAsPrintedOnWrittenSelectors, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm, env, I, P, DefinedWithPowers, ConditionHoldsWithPowers, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, intValue?_eq_some_iff, hL, hQ, complex_sqrt_eq_zero, Complex.slitPlane_ne_zero hL, Complex.slitPlane_ne_zero hQ]
  · intro E _ env t h
    by_cases hd : env "d" = 0 <;> by_cases he : env "e" = 0
    · refine ⟨rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithZeroNumerator, by simp, ?_, h.2⟩
      simp only [CoverageReading.complex, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithZeroNumerator, d0, e0, v]
      complex_defined [hd, he, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    all_goals
      refine ⟨rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormByRationalizingNumerator, by simp, ?_, h.2⟩
      simp only [CoverageReading.complex, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormByRationalizingNumerator, v]
      complex_defined [hd, he, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

end OSR.Rubi
