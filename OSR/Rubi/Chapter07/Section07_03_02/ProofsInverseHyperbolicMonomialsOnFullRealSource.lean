module

public import OSR.Rubi.Chapter07.Section07_03_02.ProofsRealCoordinateScaleSplit
public import OSR.Toolkit.AbsoluteMonomialNormalization
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private def scaleWitness : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fnDefined := fun n _ => n = "k" }

private def negativeScaleEnv (exterior : Bool) (s : String) : ℝ :=
  if s = "d" then -1 else if s = "m" then 1 / 2 else if s = "n" ∨ s = "b" then 0 else
  if s = "a" then 2 else if s = "c" then (if exterior then 2 else 1 / 2) else 1

private theorem half_not_integer : ∀ j : ℤ, (1 / 2 : ℝ) ≠ j := by
  intro j h
  have h0 : (0 : ℤ) < j := by exact_mod_cast (show (0 : ℝ) < j by linarith)
  have h1 : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
  omega

private theorem integral_zero : ∃ j : ℤ, (0 : ℝ) = j := ⟨0, by norm_num⟩
private theorem integral_one : ∃ j : ℤ, (1 : ℝ) = j := ⟨1, by norm_num⟩

/-- Test the printed rule at `p=1`, where the rational-order selector is automatic. -/
def rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsPrintedAtUnitWeightOrder : CalculusRule :=
  { rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting with
    id := rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.id ++ "AsPrintedAtUnitWeightOrder"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:17"
    conditions := [.eq (.var "p") (.int 1), .int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

def rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsPrintedAtUnitWeightOrder.heads : List HeadSemantics := []

private theorem negative_scale_source_false :
    (CoverageReading.real scaleWitness).SourceAt rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsPrintedAtUnitWeightOrder (negativeScaleEnv false) (-1) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsPrintedAtUnitWeightOrder, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      real_defined [FieldInterpretation.real, DefinedArgumentsWithPowers, CoverageReading.real, CoverageReading.real, negativeScaleEnv, scaleWitness, HeadInterpretation.none,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integral_zero]
  · filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with v hv
    have hv0 : v ≠ 0 := ne_of_lt hv
    have hpos : 0 < -v := neg_pos.mpr hv
    real_defined [FieldInterpretation.real, DefinedArgumentsWithPowers, CoverageReading.real, CoverageReading.real, rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsPrintedAtUnitWeightOrder, rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, negativeScaleEnv, hv, hv0, hpos,
      Real.rpow_zero, integral_zero, integral_one]

/-- At `d=x=-1, m=1/2, n=b=0, a=2, p=1` the residual has no real value. -/
theorem rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsPrintedAtUnitWeightOrder_not_holds_real :
    ¬ rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsPrintedAtUnitWeightOrder.HoldsForAllExponentsWithHeads rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsPrintedAtUnitWeightOrder.heads .real := by
  intro h
  have hr := h.2 scaleWitness (by simp [rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsPrintedAtUnitWeightOrder.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsPrintedAtUnitWeightOrder) rfl (negativeScaleEnv false) (-1)
    negative_scale_source_false.1 negative_scale_source_false.2
    ("I1", rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsPrintedAtUnitWeightOrder.integrals[0]!.2) (by simp [rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsPrintedAtUnitWeightOrder, rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting]) ?_ hr
  real_defined [FieldInterpretation.real, DefinedArgumentsWithPowers, CoverageReading.real, rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsPrintedAtUnitWeightOrder, rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    negativeScaleEnv, half_not_integer, Real.rpow_zero, integral_zero, integral_one]

/-- Keep the original signed factor in a locally constant ratio; the residual uses `|x|^m`. -/
def rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAbsoluteMonomialRatio : CalculusRule :=
  { absoluteMonomialRewrite rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting "d"
    (.app2 .mul absoluteMonomialFactor (inverseHyperbolicScaleWeight false)) with
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:17" }

def rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAbsoluteMonomialRatio_holds_real :
    rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting) (scale := "d")
    (B := (factorsOfProduct (inverseHyperbolicScaleWeight false)))
    (by decide) (by decide) (by decide) (by decide)

/-- The written selectors of both editions: positive integral `p`, and either
`p = 1` or rational `m` and `n`. The auxiliary `k` is not a source test. -/
def rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsWritten : CalculusRule :=
  { rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting with
    id := rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.id ++ "AsWritten"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:17"
    conditions := [.int (.var "p"), .gt (.var "p") (.int 0),
      .or (.eq (.var "p") (.int 1)) (.rat (.var "m")),
      .or (.eq (.var "p") (.int 1)) (.rat (.var "n"))]
    offCutComplex := [] }

def rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsWritten.heads : List HeadSemantics := []

private theorem written_scale_source_false :
    (CoverageReading.real scaleWitness).SourceAt rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsWritten (negativeScaleEnv false) (-1) := by
  refine ⟨?_, negative_scale_source_false.2⟩
  intro c hc
  simp only [rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsWritten, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    real_defined [FieldInterpretation.real, DefinedArgumentsWithPowers, CoverageReading.real,
      negativeScaleEnv, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integral_one]

/-- At `d=x=-1, m=1/2, n=b=0, a=2, p=1` the residual has no real value. -/
theorem rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsWritten_not_holds_real :
    ¬ rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsWritten.HoldsForAllExponentsWithHeads rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsWritten.heads .real := by
  intro h
  have hr := h.2 scaleWitness (by simp [rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsWritten.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsWritten) rfl (negativeScaleEnv false) (-1)
    written_scale_source_false.1 written_scale_source_false.2
    ("I1", rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsWritten.integrals[0]!.2) (by simp [rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsWritten, rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting]) ?_ hr
  real_defined [FieldInterpretation.real, DefinedArgumentsWithPowers, CoverageReading.real, rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsWritten, rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    negativeScaleEnv, half_not_integer, Real.rpow_zero, integral_zero, integral_one]

/-- The magnitude rewrite covers the real source for every written selector value. -/
theorem rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsWritten_covered_by_variants_real :
    rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsWritten.CoveredByVariants [] [rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAbsoluteMonomialRatio] .real := by
  refine ⟨by simp, ?_, ⟨scaleWitness, negativeScaleEnv false, -1, ?_, written_scale_source_false⟩, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · simp [rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAsWritten.heads, HeadInterpretation.Admits]
  · intro E _ env t h
    exact ⟨rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAbsoluteMonomialRatio, List.mem_singleton_self _, by simp [rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAbsoluteMonomialRatio, absoluteMonomialRewrite], h.2⟩

/-- Test the printed rule at `p=1`, where the rational-order selector is automatic. -/
def rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsPrintedAtUnitWeightOrder : CalculusRule :=
  { rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting with
    id := rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.id ++ "AsPrintedAtUnitWeightOrder"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:18"
    conditions := [.eq (.var "p") (.int 1), .int (.fn "k" (.args [.var "m"]))]
    offCutComplex := [] }

def rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsPrintedAtUnitWeightOrder.heads : List HeadSemantics := []

private theorem negative_scale_source_true :
    (CoverageReading.real scaleWitness).SourceAt rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsPrintedAtUnitWeightOrder (negativeScaleEnv true) (-1) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsPrintedAtUnitWeightOrder, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      real_defined [FieldInterpretation.real, DefinedArgumentsWithPowers, CoverageReading.real, CoverageReading.real, negativeScaleEnv, scaleWitness, HeadInterpretation.none,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integral_zero]
  · filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with v hv
    have hv0 : v ≠ 0 := ne_of_lt hv
    have hpos : 0 < -v := neg_pos.mpr hv
    real_defined [FieldInterpretation.real, DefinedArgumentsWithPowers, CoverageReading.real, CoverageReading.real, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsPrintedAtUnitWeightOrder, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, negativeScaleEnv, hv, hv0, hpos,
      Real.rpow_zero, integral_zero, integral_one]

/-- At `d=x=-1, m=1/2, n=b=0, a=2, p=1` the residual has no real value. -/
theorem rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsPrintedAtUnitWeightOrder_not_holds_real :
    ¬ rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsPrintedAtUnitWeightOrder.HoldsForAllExponentsWithHeads rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsPrintedAtUnitWeightOrder.heads .real := by
  intro h
  have hr := h.2 scaleWitness (by simp [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsPrintedAtUnitWeightOrder.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsPrintedAtUnitWeightOrder) rfl (negativeScaleEnv true) (-1)
    negative_scale_source_true.1 negative_scale_source_true.2
    ("I1", rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsPrintedAtUnitWeightOrder.integrals[0]!.2) (by simp [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsPrintedAtUnitWeightOrder, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting]) ?_ hr
  real_defined [FieldInterpretation.real, DefinedArgumentsWithPowers, CoverageReading.real, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsPrintedAtUnitWeightOrder, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    negativeScaleEnv, half_not_integer, Real.rpow_zero, integral_zero, integral_one]

/-- Keep the original signed factor in a locally constant ratio; the residual uses `|x|^m`. -/
def rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAbsoluteMonomialRatio : CalculusRule :=
  { absoluteMonomialRewrite rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting "d"
    (.app2 .mul absoluteMonomialFactor (inverseHyperbolicScaleWeight true)) with
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:18" }

def rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAbsoluteMonomialRatio_holds_real :
    rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting) (scale := "d")
    (B := (factorsOfProduct (inverseHyperbolicScaleWeight true)))
    (by decide) (by decide) (by decide) (by decide)

/-- The written selectors of both editions: positive integral `p`, and either
`p = 1` or rational `m` and `n`. The auxiliary `k` is not a source test. -/
def rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsWritten : CalculusRule :=
  { rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting with
    id := rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.id ++ "AsWritten"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:18"
    conditions := [.int (.var "p"), .gt (.var "p") (.int 0),
      .or (.eq (.var "p") (.int 1)) (.rat (.var "m")),
      .or (.eq (.var "p") (.int 1)) (.rat (.var "n"))]
    offCutComplex := [] }

def rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsWritten.heads : List HeadSemantics := []

private theorem written_scale_source_true :
    (CoverageReading.real scaleWitness).SourceAt rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsWritten (negativeScaleEnv true) (-1) := by
  refine ⟨?_, negative_scale_source_true.2⟩
  intro c hc
  simp only [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsWritten, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    real_defined [FieldInterpretation.real, DefinedArgumentsWithPowers, CoverageReading.real,
      negativeScaleEnv, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integral_one]

/-- At `d=x=-1, m=1/2, n=b=0, a=2, p=1` the residual has no real value. -/
theorem rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsWritten_not_holds_real :
    ¬ rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsWritten.HoldsForAllExponentsWithHeads rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsWritten.heads .real := by
  intro h
  have hr := h.2 scaleWitness (by simp [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsWritten.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsWritten) rfl (negativeScaleEnv true) (-1)
    written_scale_source_true.1 written_scale_source_true.2
    ("I1", rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsWritten.integrals[0]!.2) (by simp [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsWritten, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting]) ?_ hr
  real_defined [FieldInterpretation.real, DefinedArgumentsWithPowers, CoverageReading.real, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsWritten, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    negativeScaleEnv, half_not_integer, Real.rpow_zero, integral_zero, integral_one]

/-- The magnitude rewrite covers the real source for every written selector value. -/
theorem rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsWritten_covered_by_variants_real :
    rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsWritten.CoveredByVariants [] [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAbsoluteMonomialRatio] .real := by
  refine ⟨by simp, ?_, ⟨scaleWitness, negativeScaleEnv true, -1, ?_, written_scale_source_true⟩, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · simp [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAsWritten.heads, HeadInterpretation.Admits]
  · intro E _ env t h
    exact ⟨rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAbsoluteMonomialRatio, List.mem_singleton_self _, by simp [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAbsoluteMonomialRatio, absoluteMonomialRewrite], h.2⟩

end OSR.Rubi
