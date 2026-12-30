module

public import OSR.Rubi.Chapter01.Section01_02_02_07.ProofsOfQuarticPolynomialWeightOrderRaising
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.QuarticWeightOrderRaising
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # A regular polynomial-weight input at a zero literal divisor -/

namespace OSR.Rubi.QuarticPolynomialWeightOrderRaising
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private abbrev sample {K : Type} [Ring K] : String → K := fun s =>
  if s = "a" then -1 else if s = "b" then 0 else if s = "q" then -2 else 1

private def oneFunction {K : Type} [One K] (E : HeadInterpretation K) : HeadInterpretation K :=
  { E with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

private theorem oneFunction_admits {K : Type} [One K] {E : HeadInterpretation K}
    {sel : HeadSemantics → Option (HeadMeaning K)} (h : E.Admits sel heads) :
    (oneFunction E).Admits sel heads := by
  intro p hp m hm
  cases m <;> exact h p hp _ hm

private theorem poly_one {K : Type} [Field K] :
    Heads.IsPolynomialFunction (⟨fun _ => 1, fun _ => True⟩ : PartialFunction K) := by
  refine ⟨1, fun t => ⟨trivial, ?_⟩⟩
  simp

private theorem poly_one_degree {K : Type} [Field K] [Infinite K] :
    Heads.polynomialOfFunction (fun _ : K => 1) = 1 :=
  Heads.polynomialOfFunction_eq (fun _ => by simp)

private theorem witness_poly_tests {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} {E : HeadInterpretation K}
    (he : I.ext = oneFunction E)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hlt : I.lt 0 2) (full : Bool) :
    ∀ s ∈ polynomialTests full, ConditionHoldsWithPowers I P (sample : String → K) s := by
  have hpoly := (hP [(⟨fun _ : K => 1, fun _ => True⟩ : PartialFunction K)] []).2 poly_one
  have hdeg := hX.1 [fun _ : K => 1] []
  have hdom := (hX.2 [(⟨fun _ : K => 1, fun _ => True⟩ : PartialFunction K)] []).2
    ⟨poly_one, by simp [poly_one_degree]⟩
  intro s hs
  cases full <;>
    simp only [polynomialTests, parent, Bool.false_eq_true, ite_false, ite_true, rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction,
      rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction,
      List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hs <;>
    rcases hs with rfl | rfl
  case false.inl | true.inl =>
    refine ⟨trivial, ⟨⟨1, ?_⟩, trivial⟩, ?_⟩
    · simp [DefinedWithPowers, DefinedArgumentsWithPowers, he, oneFunction, Expr.args]
    · simpa [Heads.isPolynomial, evalBodiesAsFunctionsWithPowers, evalWithPowers,
        evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
        he, oneFunction, Expr.args] using hpoly
  all_goals
    refine ⟨trivial, ⟨trivial, ⟨⟨1, ?_⟩, trivial⟩, ?_⟩, Or.inl ?_⟩
    · simp [Defined, DefinedArguments, he, oneFunction, Expr.args]
    · simpa [Heads.polynomialDegree, evalBodiesAsFunctions, evalWithPowers,
        evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments,
        he, oneFunction, Expr.args] using hdom
    · have heval : I.ext.bind Heads.polynomialDegree.sym [fun _ : K => 1] [] = 0 := by
        simpa [Heads.polynomialDegreeMeaning, poly_one_degree] using hdeg
      have heval' : E.bind ⟨"rubi1", "Expon"⟩ [fun _ : K => 1] [] = 0 := by
        simpa [he, oneFunction, Heads.polynomialDegree] using heval
      simpa [evalWithPowers, evalArgumentsWithPowers, evalBodies, eval, evalArguments,
        he, oneFunction, Expr.args, heval'] using hlt

private theorem witness_conditions_real (E : HeadInterpretation ℝ) (hE : (oneFunction E).Admits HeadSemantics.real heads)
    (full : Bool) : ∀ s ∈ (asPrinted full).conditions, (CoverageReading.real (oneFunction E)).condition sample s := by
  intro s hs
  simp only [asPrinted, writtenTests, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with hs | rfl | rfl
  · exact witness_poly_tests rfl (hE Heads.isPolynomial (by simp [heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [heads]) _ rfl) (by change (0 : ℝ) < 2; norm_num) full s hs
  · real_defined [CoverageReading.real, q, v, sample, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      intValue?_eq_some_iff]
  · real_defined [CoverageReading.real, q, v, z, sample, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]

private theorem witness_source_real (E : HeadInterpretation ℝ) (hE : (oneFunction E).Admits HeadSemantics.real heads)
    (full : Bool) : (CoverageReading.real (oneFunction E)).SourceAt (asPrinted full) sample 2 := by
  refine ⟨witness_conditions_real E hE full, ?_⟩
  filter_upwards [quartic_order_raising_sample.2] with t ⟨hd, hQ⟩
  have hroot := real_root_ne_zero (u := -1+t^4) (by simpa using hQ)
  have hd' : 0 < (1 : ℝ) + t^2 := by simpa using hd
  have hQ' : 1 < t^4 := by linarith
  have hint : intValue? (2 : ℝ) = some 2 := by rw [intValue?_eq_some_iff]; norm_num
  cases full <;>
    real_defined [CoverageReading.real, asPrinted, parent, rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction,
      rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction, sample,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, DefinedArgumentsWithPowers, oneFunction, Function.update,
      Expr.args, hd', hQ', hQ'.le, hint, hroot, Real.rpow_natCast]

private theorem integral_lookup (full : Bool) : ∀ i ∈ (asPrinted full).integrals,
    (asPrinted full).integrals.lookup i.1 = some i.2 := by
  cases full <;> intro i hi <;> simp [asPrinted, parent, rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction,
      rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction] at hi ⊢ <;> cases hi <;> rfl

/-- At a source with constant polynomial `1`, the literal reciprocal of
`2*d*(q+1)*(c*d²-b*d*e+a*e²)` has no value. -/
theorem not_holds_written_real (full : Bool) :
    ¬ (asPrinted full).HoldsForAllExponentsWithHeads heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have he := oneFunction_admits hE
  have hs := witness_source_real E he full
  have rootQuotient := h.2 (oneFunction E) he
  refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted full)
    (I := FieldInterpretation.real.withHeadInterpretation (oneFunction E))
    (P := PowerExtension.realWithHeads (oneFunction E))
    (D := (CoverageReading.real (oneFunction E)).defined (asPrinted full))
    (C := (CoverageReading.real (oneFunction E)).condition)
    (by cases full <;> rfl) (integral_lookup full) sample 2 hs.1 hs.2 ?_ ?_
  · intro Φ bad
    cases full <;> have hv := bad.1.2 <;>
      real_defined [CoverageReading.real, asPrinted, parent, rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction,
      rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction, sample,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        intValue?_eq_some_iff, Expr.closed, Function.update, Real.rpow_natCast] at hv
  · cases full <;> exact rootQuotient

private theorem witness_source_complex (E : HeadInterpretation ℂ) (hE : (oneFunction E).Admits HeadSemantics.complex heads)
    (full : Bool) : (CoverageReading.complex (oneFunction E)).SourceAt (asPrinted full) sample 2 := by
  constructor
  · intro s hs
    simp only [asPrinted, writtenTests, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hs | rfl | rfl
    · refine conditionHoldsWithPrincipalValues_of_conditionHoldsWithPowers
        (PrincipalValueLaws.complexWithHeads (oneFunction E)) ?_ ?_
      · cases full <;> simp only [polynomialTests, parent, Bool.false_eq_true, ite_false, ite_true,
          rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction,
      rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hs <;>
          rcases hs with rfl | rfl <;> decide
      · exact witness_poly_tests rfl (hE Heads.isPolynomial (by simp [heads]) _ rfl)
          (hE Heads.polynomialDegree (by simp [heads]) _ rfl) (by norm_num [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]) full s hs
    · norm_num [q, v, CoverageReading.complex, asPrinted, parent, rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction,
      rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction, sample,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPrincipalValues, ConditionHoldsWithPowers, evalWithPowers, Expr.variesWith, Expr.varList,
    Expr.closed, Expr.args, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.cpow_neg_one, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Function.update, assignmentWithIntegralValues, List.lookup, oneFunction]
    · norm_num [q, v, z, CoverageReading.complex, asPrinted, parent, rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction,
      rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction, sample,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPrincipalValues, ConditionHoldsWithPowers, evalWithPowers, Expr.variesWith, Expr.varList,
    Expr.closed, Expr.args, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.cpow_neg_one, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Function.update, assignmentWithIntegralValues, List.lookup, oneFunction]
  · have hd : ∀ᶠ t : ℂ in 𝓝 2, 1+t^2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun t : ℂ => 1+t^2) 2 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
    have hQ : ∀ᶠ t : ℂ in 𝓝 2, -1+t^4 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun t : ℂ => -1+t^4) 2 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
    filter_upwards [hd, hQ] with t hd hQ
    cases full <;> norm_num [hd, hQ, complex_sqrt_ne_zero hQ, CoverageReading.complex, asPrinted, parent, rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction,
      rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction, sample,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
    ConditionHoldsWithPrincipalValues, ConditionHoldsWithPowers, evalWithPowers, Expr.variesWith, Expr.varList,
    Expr.closed, Expr.args, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.cpow_neg_one, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Function.update, assignmentWithIntegralValues, List.lookup, oneFunction]

/-- The principal-value policy for constants does not make a zero divisor
invertible. The varying source square root is regular around `2`. -/
theorem not_holds_written_complex (full : Bool) :
    ¬ (asPrinted full).HoldsForAllExponentsWithHeads heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have he := oneFunction_admits hE
  have hs := witness_source_complex E he full
  have rootQuotient := (h.2 (oneFunction E) he).2.2
  refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted full)
    (I := FieldInterpretation.complex.withHeadInterpretation (oneFunction E))
    (P := PowerExtension.complexWithHeads (oneFunction E))
    (D := (CoverageReading.complex (oneFunction E)).defined (asPrinted full))
    (C := (CoverageReading.complex (oneFunction E)).condition)
    (by cases full <;> rfl) (integral_lookup full) sample 2 hs.1 hs.2 ?_ ?_
  · intro Φ bad
    cases full <;> have hv := bad.1.2 <;> norm_num [CoverageReading.complex, asPrinted, parent, rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction,
        rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction, sample,
      HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers, DefinedArgumentsWithPowers,
      ConditionHoldsWithPrincipalValues, ConditionHoldsWithPowers, evalWithPowers, Expr.variesWith, Expr.varList,
      Expr.closed, Expr.args, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      intValue?_eq_some_iff, Complex.cpow_ofNat, Complex.cpow_neg_one, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Function.update, assignmentWithIntegralValues, List.lookup, oneFunction] at hv
  · cases full <;> exact rootQuotient

private theorem nonzero_slope_of_source {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (full : Bool) {env : String → K} {t : K}
    (h : DefinedWithPowers I P (Function.update env "x" t) (asPrinted full).body)
    (hd : env "d" = 0) : env "e" ≠ 0 := by
  have hD : P.powDefined (env "d" + env "e"*t^2) (env "q") := by
    cases full <;>
      simpa [asPrinted, parent, rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction,
      rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction, Expr.closed, evalWithPowers, L.pow.pow_two] using
        (h.1.1.2.2.resolve_left (fun hz => by simp [Expr.closed] at hz))
  intro he
  exact L.pow.ne_zero _ _ hD (by simp [hd, he])

theorem family_covered_real (full : Bool) :
    (asPrinted full).CoveredByVariants heads [raiseWeight full false, raiseWeight full true] .real := by
  refine ⟨by simp, charts_keep_source full, ?_, fun E _ => ?_⟩
  · have hh : AllHeadsHaveMeaning HeadSemantics.real heads := by
      simp [heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]
    obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hh
    exact ⟨oneFunction E, sample, 2, oneFunction_admits hE, witness_source_real E (oneFunction_admits hE) full⟩
  · refine select_chart (.real E) full ?_ ?_ ?_ ?_ ?_
    · intro env t h
      have hv := (h.1 (.gt (z (-1)) q) (by simp [asPrinted, writtenTests])).2.2
      have hv' : env "q" < -1 := by simpa [CoverageReading.real, q, v, z, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hv
      exact fun hz => (ne_of_lt hv') (by linear_combination hz)
    · intro env t h hd
      have hv := h.2.self_of_nhds
      exact nonzero_slope_of_source (InterpretationLaws.realWithHeads E) full
        (t := t) (by cases full <;> exact hv) hd
    · intro env hd
      exact ⟨trivial, trivial, by simpa [d, v, z, evalWithPowers] using hd⟩
    · intro env homogeneous hn
      cases homogeneous <;> exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial,
        by simpa [den, q, v, d, e, z, mul, add, evalWithPowers] using hn⟩
    · intro env t h homogeneous
      cases full <;> cases homogeneous <;> exact h.2

theorem family_covered_complex (full : Bool) :
    (asPrinted full).CoveredByVariants heads [raiseWeight full false, raiseWeight full true] .complex := by
  refine ⟨by simp, charts_keep_source full, ?_, fun E _ => ?_⟩
  · have hh : AllHeadsHaveMeaning HeadSemantics.complex heads := by
      simp [heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]
    obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hh
    exact ⟨oneFunction E, sample, 2, oneFunction_admits hE, witness_source_complex E (oneFunction_admits hE) full⟩
  · refine select_chart (.complex E) full ?_ ?_ ?_ ?_ ?_
    · intro env t h
      have hv := (h.1 (.gt (z (-1)) q) (by simp [asPrinted, writtenTests])).2.2.2.2
      have hv' : (env "q").re < -1 := by simpa [CoverageReading.complex, q, v, z, evalWithPowers] using hv
      intro hz
      apply ne_of_lt hv'
      simpa using congrArg Complex.re (show env "q" = -1 by linear_combination hz)
    · intro env t h hd
      have hbody := definedWithPowers_of_hasValueOffCuts (PrincipalValueLaws.complexWithHeads E)
        (e := (asPrinted full).body) (varying := (asPrinted full).varyingVariables)
        (by cases full <;> decide) h.2.self_of_nhds
      exact nonzero_slope_of_source (InterpretationLaws.complexWithHeads E) full
        (t := t) (by cases full <;> exact hbody) hd
    · intro env hd
      exact ⟨trivial, trivial, by simpa [d, v, z, evalWithPowers] using hd⟩
    · intro env homogeneous hn
      cases homogeneous <;> exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, trivial,
        by simpa [den, q, v, d, e, z, mul, add, evalWithPowers] using hn⟩
    · intro env t h homogeneous
      cases full <;> cases homogeneous <;> exact h.2

end OSR.Rubi.QuarticPolynomialWeightOrderRaising

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower QuarticPolynomialWeightOrderRaising

/-- The literal rule with its historical polynomial and order selectors. -/
def rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionAsPrinted : CalculusRule := { asPrinted true with
    conditions := writtenTests true
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:3" }

noncomputable def rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionAsPrinted.heads : List OSR.HeadSemantics :=
  [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- Raise the weight order without the quartic resultant. -/
def rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightWithoutResultant : CalculusRule := { raiseWeight true false with
    result := (raiseWeight true false).result
    integrals := [("I1", residual true false)]
    conditions := polynomialTests true ++ [.ne (den false) (z 0)]
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:3" }

noncomputable def rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightWithoutResultant.heads : List OSR.HeadSemantics :=
  [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- Raise the weight order on the zero-intercept chart. -/
def rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightAtZeroIntercept : CalculusRule := { raiseWeight true true with
    result := (raiseWeight true true).result
    integrals := [("I1", residual true true)]
    conditions := polynomialTests true ++ [.eq d (z 0)] ++ [.ne (den true) (z 0)]
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:3" }

noncomputable def rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightAtZeroIntercept.heads : List OSR.HeadSemantics :=
  [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

theorem rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightWithoutResultant_holds_real :
    rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightWithoutResultant.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightWithoutResultant.heads .real :=
  chart_holds_real true false

theorem rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightAtZeroIntercept_holds_real :
    rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightAtZeroIntercept.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightAtZeroIntercept.heads .real :=
  chart_holds_real true true

/-- At `x = 2` the source is regular, but the printed coefficient divides by a zero quartic resultant. -/
theorem rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionAsPrinted.heads .real :=
  not_holds_written_real true

theorem rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionAsPrinted_covered_by_variants_real :
    rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionAsPrinted.CoveredByVariants rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionAsPrinted.heads
      [rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightWithoutResultant,
        rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightAtZeroIntercept] .real :=
  family_covered_real true

theorem rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightWithoutResultant_holds_complex :
    rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightWithoutResultant.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightWithoutResultant.heads .complex :=
  chart_holds_complex true false

theorem rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightAtZeroIntercept_holds_complex :
    rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightAtZeroIntercept.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightAtZeroIntercept.heads .complex :=
  chart_holds_complex true true

/-- At `x = 2` the source is regular, but the printed coefficient divides by a zero quartic resultant. -/
theorem rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionAsPrinted.heads .complex :=
  not_holds_written_complex true

theorem rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionAsPrinted.CoveredByVariants rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionAsPrinted.heads
      [rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightWithoutResultant,
        rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReductionRaiseWeightAtZeroIntercept] .complex :=
  family_covered_complex true

/-- The literal rule with its historical polynomial and order selectors. -/
def rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionAsPrinted : CalculusRule := { asPrinted false with
    conditions := writtenTests false
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:4" }

noncomputable def rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionAsPrinted.heads : List OSR.HeadSemantics :=
  [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- Raise the weight order without the quartic resultant. -/
def rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightWithoutResultant : CalculusRule := { raiseWeight false false with
    result := (raiseWeight false false).result
    integrals := [("I1", residual false false)]
    conditions := polynomialTests false ++ [.ne (den false) (z 0)]
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:4" }

noncomputable def rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightWithoutResultant.heads : List OSR.HeadSemantics :=
  [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

/-- Raise the weight order on the zero-intercept chart. -/
def rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightAtZeroIntercept : CalculusRule := { raiseWeight false true with
    result := (raiseWeight false true).result
    integrals := [("I1", residual false true)]
    conditions := polynomialTests false ++ [.eq d (z 0)] ++ [.ne (den true) (z 0)]
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:4" }

noncomputable def rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightAtZeroIntercept.heads : List OSR.HeadSemantics :=
  [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

theorem rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightWithoutResultant_holds_real :
    rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightWithoutResultant.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightWithoutResultant.heads .real :=
  chart_holds_real false false

theorem rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightAtZeroIntercept_holds_real :
    rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightAtZeroIntercept.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightAtZeroIntercept.heads .real :=
  chart_holds_real false true

/-- At `x = 2` the source is regular, but the printed coefficient divides by a zero quartic resultant. -/
theorem rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionAsPrinted.heads .real :=
  not_holds_written_real false

theorem rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionAsPrinted_covered_by_variants_real :
    rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionAsPrinted.CoveredByVariants rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionAsPrinted.heads
      [rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightWithoutResultant,
        rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightAtZeroIntercept] .real :=
  family_covered_real false

theorem rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightWithoutResultant_holds_complex :
    rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightWithoutResultant.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightWithoutResultant.heads .complex :=
  chart_holds_complex false false

theorem rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightAtZeroIntercept_holds_complex :
    rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightAtZeroIntercept.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightAtZeroIntercept.heads .complex :=
  chart_holds_complex false true

/-- At `x = 2` the source is regular, but the printed coefficient divides by a zero quartic resultant. -/
theorem rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionAsPrinted.heads .complex :=
  not_holds_written_complex false

theorem rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionAsPrinted.CoveredByVariants rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionAsPrinted.heads
      [rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightWithoutResultant,
        rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReductionRaiseWeightAtZeroIntercept] .complex :=
  family_covered_complex false

end OSR.Rubi
