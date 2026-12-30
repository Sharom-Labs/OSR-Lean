module

public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsForResidualConstantsWithoutEvaluationAtRoot
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Undefined written residual constants for a stationary binomial

The historical selectors permit `e=0`. With `n=p=d=1` and `m=±1`, the
remainder modulo `n` vanishes and the literal divisor contains `e` raised
to `3` or `1`. The source is regular near `1`. The very same local sources
also witness that the stationary/moving repair is not vacuous.
-/

namespace OSR.Rubi.ResidualWithoutRootEvaluation
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private def sample {K : Type} [Ring K] (positiveM : Bool) (k : String) : K :=
  if k = "e" then 0 else if k = "q" then -2 else if k = "n2" then 2
  else if k = "m" then (if positiveM then 1 else -1) else 1

/-- Modulo the witness divisor `1`, the printed remainder at both witness
    parameter pairs is zero. No other function-metavariable call is needed. -/
private def witnessHeads {K : Type} [Zero K] : HeadInterpretation K :=
  { HeadInterpretation.none with fnDefined := fun name _ => name = "r" }

private theorem witness_source_real (positiveM full : Bool) :
    (CoverageReading.real witnessHeads).SourceAt (asPrinted positiveM full) (sample positiveM) 1 := by
  constructor
  · cases positiveM <;> cases full <;>
      real_defined [CoverageReading.real, asPrinted, atWrittenConditions, orderTests, disc, sample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [stationary_sample_domain full] with t ⟨ht, hQ⟩
    cases positiveM <;> cases full <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at hQ <;>
      real_defined [CoverageReading.real, asPrinted, atWrittenConditions, parent, rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction, rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction, rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction, rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction,
        sample, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        Function.update, ht, hQ, ht.ne', hQ.ne']

local macro "check_complex_witness" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [CoverageReading.complex, asPrinted, atWrittenConditions, parent, orderTests, disc,
    rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction, rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction, rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction, rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction, sample, witnessHeads, HeadInterpretation.none,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
    evalWithPowers, evalArgumentsWithPowers, Expr.variesWith, Expr.varList, Expr.closed,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_ofNat, Complex.cpow_natCast, Complex.cpow_neg_one, Complex.cpow_one, Complex.one_cpow,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    assignmentWithIntegralValues, Function.update, List.lookup, List.head!, $ts,*])

private theorem witness_source_complex (positiveM full : Bool) :
    (CoverageReading.complex witnessHeads).SourceAt (asPrinted positiveM full) (sample positiveM) 1 := by
  constructor
  · cases positiveM <;> cases full <;> check_complex_witness []
  · have hx : ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num))
    have hbin : ∀ᶠ t : ℂ in 𝓝 1, 1 + t^2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun t : ℂ => 1 + t^2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    have htrin : ∀ᶠ t : ℂ in 𝓝 1, 1 + t + t^2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun t : ℂ => 1 + t + t^2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [hx, hbin, htrin] with t hx hb ht
    have hx0 := Complex.slitPlane_ne_zero hx
    have hb0 := Complex.slitPlane_ne_zero hb
    have ht0 := Complex.slitPlane_ne_zero ht
    cases positiveM <;> cases full <;>
      check_complex_witness [hx, hb, ht, hx0, hb0, ht0]

private theorem integral_lookup (positiveM full : Bool) :
    ∀ i ∈ (asPrinted positiveM full).integrals,
      (asPrinted positiveM full).integrals.lookup i.1 = some i.2 := by
  cases positiveM <;> cases full <;> intro i hi <;>
    simp [asPrinted, atWrittenConditions, parent, rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction, rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction, rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction, rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction] at hi <;> subst i <;> rfl

/-- The negative literal exponent on the written zero divisor is undefined,
    independently of the value assigned to the residual primitive. -/
theorem written_not_holds_real (positiveM full : Bool) :
    ¬ (asPrinted positiveM full).HoldsForAllExponentsWithHeads [] .real := by
  intro h
  let E : HeadInterpretation ℝ := witnessHeads
  have hs := witness_source_real positiveM full
  have H := h.2 E (by simp [HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted positiveM full)
    (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E)
    (D := (CoverageReading.real E).defined (asPrinted positiveM full))
    (C := (CoverageReading.real E).condition) (by cases positiveM <;> cases full <;> rfl)
    (integral_lookup positiveM full) _ 1 hs.1 hs.2 ?_ ?_
  · intro Φ
    cases positiveM <;> cases full <;>
      real_defined [CoverageReading.real, asPrinted, atWrittenConditions, parent, rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction, rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction, rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction, rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction,
        sample, E, witnessHeads, HeadInterpretation.none, FieldInterpretation.withHeadInterpretation,
        PowerExtension.realWithHeads, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
        assignmentWithIntegralValues, Function.update, Expr.closed, Expr.args]
  · cases positiveM <;> cases full <;> exact H

/-- Principal values of the constant bases still do not define division by zero. -/
theorem written_not_holds_complex (positiveM full : Bool) :
    ¬ (asPrinted positiveM full).HoldsForAllExponentsWithHeads [] .complex := by
  intro h
  let E : HeadInterpretation ℂ := witnessHeads
  have hs := witness_source_complex positiveM full
  have H := (h.2 E (by simp [HeadInterpretation.Admits])).2.2
  refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted positiveM full)
    (I := FieldInterpretation.complex.withHeadInterpretation E) (P := PowerExtension.complexWithHeads E)
    (D := (CoverageReading.complex E).defined (asPrinted positiveM full))
    (C := (CoverageReading.complex E).condition) (by cases positiveM <;> cases full <;> rfl)
    (integral_lookup positiveM full) _ 1 hs.1 hs.2 ?_ H
  intro Φ
  cases positiveM <;> cases full <;> check_complex_witness [E, Expr.args]

private theorem same_source (positiveM full : Bool) :
    ∀ r ∈ [byParts (parent positiveM full) full, atStationary (parent positiveM full) full],
      r.x = (asPrinted positiveM full).x ∧ r.body = (asPrinted positiveM full).body ∧
        r.independent = (asPrinted positiveM full).independent := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem family_covered_real (positiveM full : Bool) :
    (asPrinted positiveM full).CoveredByVariants []
      [byParts (parent positiveM full) full, atStationary (parent positiveM full) full] .real := by
  exact ⟨by simp, same_source positiveM full,
    ⟨witnessHeads, sample positiveM, 1, by simp [HeadInterpretation.Admits], witness_source_real positiveM full⟩,
    fun E _ => real_covers_at E positiveM full⟩

theorem family_covered_complex (positiveM full : Bool) :
    (asPrinted positiveM full).CoveredByVariants []
      [byParts (parent positiveM full) full, atStationary (parent positiveM full) full] .complex := by
  exact ⟨by simp, same_source positiveM full,
    ⟨witnessHeads, sample positiveM, 1, by simp [HeadInterpretation.Admits], witness_source_complex positiveM full⟩,
    fun E _ => complex_covers_at E positiveM full⟩

end OSR.Rubi.ResidualWithoutRootEvaluation

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower ResidualWithoutRootEvaluation

/-- Historical selectors and the unmodified printed result. -/
def rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted : CalculusRule :=
  { atWrittenConditions rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction true true with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:21" }

noncomputable def rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted.heads : List HeadSemantics := []

/-- Raise the binomial order without evaluating the trinomial at its root. -/
def rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionByPartsWithoutRootEvaluation : CalculusRule :=
  { byParts rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction true with
    conditions := movingTests
    result := (byParts rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction true).result
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:21" }

/-- Factor out the constant binomial power for `e=0`. -/
def rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomialAsListed : CalculusRule :=
  { atStationary rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction true with
    conditions := stationaryTests
    result := (atStationary rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction true).result
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:21" }

/-- At `x = 1` the stationary witness `e = 0` gives a regular source,
    but a reciprocal in the written result has a zero divisor. -/
theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted.heads .real :=
  written_not_holds_real true true

theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionByPartsWithoutRootEvaluation_holds_real :
    rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionByPartsWithoutRootEvaluation.HoldsForAllExponents .real :=
  (family_holds_real true true).1

theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomialAsListed_holds_real :
    rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomialAsListed.HoldsForAllExponents .real :=
  (family_holds_real true true).2

theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted_covered_by_variants_real :
    rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted.CoveredByVariants []
      [rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionByPartsWithoutRootEvaluation,
        rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomialAsListed] .real :=
  family_covered_real true true

/-- At `x = 1` the stationary witness `e = 0` gives a regular source,
    but a reciprocal in the written result has a zero divisor. -/
theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted.heads .complex :=
  written_not_holds_complex true true

theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionByPartsWithoutRootEvaluation_holds_complex :
    rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionByPartsWithoutRootEvaluation.HoldsForAllExponents .complex :=
  (family_holds_complex true true).1

theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomialAsListed_holds_complex :
    rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomialAsListed.HoldsForAllExponents .complex :=
  (family_holds_complex true true).2

theorem rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted.CoveredByVariants []
      [rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionByPartsWithoutRootEvaluation,
        rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomialAsListed] .complex :=
  family_covered_complex true true

/-- Historical selectors and the unmodified printed result. -/
def rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAsPrinted : CalculusRule :=
  { atWrittenConditions rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction true false with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:22" }

noncomputable def rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAsPrinted.heads : List HeadSemantics := []

/-- Raise the binomial order without evaluating the trinomial at its root. -/
def rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionByPartsWithoutRootEvaluation : CalculusRule :=
  { byParts rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction false with
    conditions := movingTests
    result := (byParts rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction false).result
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:22" }

/-- Factor out the constant binomial power for `e=0`. -/
def rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtStationaryBinomialAsListed : CalculusRule :=
  { atStationary rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction false with
    conditions := stationaryTests
    result := (atStationary rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction false).result
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:22" }

/-- At `x = 1` the stationary witness `e = 0` gives a regular source,
    but a reciprocal in the written result has a zero divisor. -/
theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .real :=
  written_not_holds_real true false

theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionByPartsWithoutRootEvaluation_holds_real :
    rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionByPartsWithoutRootEvaluation.HoldsForAllExponents .real :=
  (family_holds_real true false).1

theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtStationaryBinomialAsListed_holds_real :
    rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtStationaryBinomialAsListed.HoldsForAllExponents .real :=
  (family_holds_real true false).2

theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAsPrinted_covered_by_variants_real :
    rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAsPrinted.CoveredByVariants []
      [rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionByPartsWithoutRootEvaluation,
        rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtStationaryBinomialAsListed] .real :=
  family_covered_real true false

/-- At `x = 1` the stationary witness `e = 0` gives a regular source,
    but a reciprocal in the written result has a zero divisor. -/
theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .complex :=
  written_not_holds_complex true false

theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionByPartsWithoutRootEvaluation_holds_complex :
    rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionByPartsWithoutRootEvaluation.HoldsForAllExponents .complex :=
  (family_holds_complex true false).1

theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtStationaryBinomialAsListed_holds_complex :
    rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtStationaryBinomialAsListed.HoldsForAllExponents .complex :=
  (family_holds_complex true false).2

theorem rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAsPrinted.CoveredByVariants []
      [rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionByPartsWithoutRootEvaluation,
        rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReductionAtStationaryBinomialAsListed] .complex :=
  family_covered_complex true false

/-- Historical selectors and the unmodified printed result. -/
def rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted : CalculusRule :=
  { atWrittenConditions rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction false true with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:23" }

noncomputable def rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted.heads : List HeadSemantics := []

/-- Raise the binomial order without evaluating the trinomial at its root. -/
def rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionByPartsWithoutRootEvaluation : CalculusRule :=
  { byParts rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction true with
    conditions := movingTests
    result := (byParts rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction true).result
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:23" }

/-- Factor out the constant binomial power for `e=0`. -/
def rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomialAsListed : CalculusRule :=
  { atStationary rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction true with
    conditions := stationaryTests
    result := (atStationary rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction true).result
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:23" }

/-- At `x = 1` the stationary witness `e = 0` gives a regular source,
    but a reciprocal in the written result has a zero divisor. -/
theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted.heads .real :=
  written_not_holds_real false true

theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionByPartsWithoutRootEvaluation_holds_real :
    rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionByPartsWithoutRootEvaluation.HoldsForAllExponents .real :=
  (family_holds_real false true).1

theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomialAsListed_holds_real :
    rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomialAsListed.HoldsForAllExponents .real :=
  (family_holds_real false true).2

theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted_covered_by_variants_real :
    rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted.CoveredByVariants []
      [rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionByPartsWithoutRootEvaluation,
        rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomialAsListed] .real :=
  family_covered_real false true

/-- At `x = 1` the stationary witness `e = 0` gives a regular source,
    but a reciprocal in the written result has a zero divisor. -/
theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted.heads .complex :=
  written_not_holds_complex false true

theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionByPartsWithoutRootEvaluation_holds_complex :
    rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionByPartsWithoutRootEvaluation.HoldsForAllExponents .complex :=
  (family_holds_complex false true).1

theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomialAsListed_holds_complex :
    rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomialAsListed.HoldsForAllExponents .complex :=
  (family_holds_complex false true).2

theorem rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAsPrinted.CoveredByVariants []
      [rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionByPartsWithoutRootEvaluation,
        rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReductionAtStationaryBinomialAsListed] .complex :=
  family_covered_complex false true

/-- Historical selectors and the unmodified printed result. -/
def rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAsPrinted : CalculusRule :=
  { atWrittenConditions rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction false false with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:24" }

noncomputable def rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAsPrinted.heads : List HeadSemantics := []

/-- Raise the binomial order without evaluating the trinomial at its root. -/
def rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionByPartsWithoutRootEvaluation : CalculusRule :=
  { byParts rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction false with
    conditions := movingTests
    result := (byParts rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction false).result
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:24" }

/-- Factor out the constant binomial power for `e=0`. -/
def rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtStationaryBinomialAsListed : CalculusRule :=
  { atStationary rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction false with
    conditions := stationaryTests
    result := (atStationary rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction false).result
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:24" }

/-- At `x = 1` the stationary witness `e = 0` gives a regular source,
    but a reciprocal in the written result has a zero divisor. -/
theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .real :=
  written_not_holds_real false false

theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionByPartsWithoutRootEvaluation_holds_real :
    rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionByPartsWithoutRootEvaluation.HoldsForAllExponents .real :=
  (family_holds_real false false).1

theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtStationaryBinomialAsListed_holds_real :
    rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtStationaryBinomialAsListed.HoldsForAllExponents .real :=
  (family_holds_real false false).2

theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAsPrinted_covered_by_variants_real :
    rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAsPrinted.CoveredByVariants []
      [rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionByPartsWithoutRootEvaluation,
        rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtStationaryBinomialAsListed] .real :=
  family_covered_real false false

/-- At `x = 1` the stationary witness `e = 0` gives a regular source,
    but a reciprocal in the written result has a zero divisor. -/
theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .complex :=
  written_not_holds_complex false false

theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionByPartsWithoutRootEvaluation_holds_complex :
    rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionByPartsWithoutRootEvaluation.HoldsForAllExponents .complex :=
  (family_holds_complex false false).1

theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtStationaryBinomialAsListed_holds_complex :
    rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtStationaryBinomialAsListed.HoldsForAllExponents .complex :=
  (family_holds_complex false false).2

theorem rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAsPrinted.CoveredByVariants []
      [rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionByPartsWithoutRootEvaluation,
        rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReductionAtStationaryBinomialAsListed] .complex :=
  family_covered_complex false false

end OSR.Rubi
