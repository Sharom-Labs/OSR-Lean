module

public import OSR.Rubi.Chapter01.Section01_01_04_02.StatedRules005To019
public import OSR.Toolkit.AbsoluteMonomialNormalization
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_04_02.ProofsRules005To019OfXPowerAndPowerOfXPowerSumByRewriting
import OSR.Toolkit.RealScaleFromNonintegerCoordinateOrder
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! Negative scales in the real improper-binomial monomial rewrites. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private def splitIntegerWitness : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fnDefined := fun name _ => name = "k" }

def negativeScaleSplitIntegerCondition : Condition := .int (.fn "k" (.args [(.var "m")]))

def negativeScaleDifferenceOfOrders : Expr := .app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))
def negativeScaleDegreeQuotient : Expr := .app2 .mul
  (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p")))
    (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.int 1))
  (.pow negativeScaleDifferenceOfOrders (.int (-1)))

def negativeScaleBinomialBasePower : Expr := .pow
  (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j")))
    (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")

private theorem half_not_int : ∀ z : ℤ, (1 / 2 : ℝ) ≠ (z : ℝ) := by
  intro z h
  have h0 : (0 : ℝ) < z := by linarith
  have h1 : (z : ℝ) < 1 := by linarith
  have h0' : (0 : ℤ) < z := by exact_mod_cast h0
  have h1' : z < 1 := by exact_mod_cast h1
  omega

private theorem base_positive_near_neg_one : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < 2 * v ^ 2 + v :=
  (show ContinuousAt (fun v : ℝ => 2 * v ^ 2 + v) (-1) by fun_prop).eventually
    (lt_mem_nhds (by norm_num))

private theorem negative_near_neg_one : ∀ᶠ v : ℝ in 𝓝 (-1), v < 0 :=
  gt_mem_nhds (by norm_num)

/-- The source selectors, with the integer split parameter used to
translate the written `IntPart`/`FracPart`. -/
def rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAsPrinted : CalculusRule :=
  { rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewriting with
    id := rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewriting.id ++ "AsPrinted"
    conditions := [negativeScaleSplitIntegerCondition, .nint (.var "p"), .ne (.var "n") (.var "j"),
      .int negativeScaleDegreeQuotient, .gt (.int 0) negativeScaleDegreeQuotient] }

def rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAsPrinted.heads : List HeadSemantics := []

private noncomputable def witness005 (s : String) : ℝ :=
  if s = "c" then -1 else if s = "a" ∨ s = "j" then 2 else
    if s = "m" ∨ s = "p" then 1 / 2 else 1

private theorem written005_instance :
    (CoverageReading.real splitIntegerWitness).SourceAt rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAsPrinted witness005 (-1) := by
  let r := rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAsPrinted
  change (CoverageReading.real splitIntegerWitness).SourceAt r witness005 (-1)
  refine ⟨?_, ?_⟩
  · real_defined [CoverageReading.real, r, rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAsPrinted,
      negativeScaleSplitIntegerCondition, negativeScaleDegreeQuotient, negativeScaleDifferenceOfOrders, witness005, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, splitIntegerWitness, HeadInterpretation.none, intValue?_eq_some_iff, half_not_int]
    refine ⟨by simp [DefinedArgumentsWithPowers, DefinedWithPowers], fun z hz => half_not_int z ?_⟩
    exact (FieldInterpretation.real.toInt?_eq _ _).1 hz
  · filter_upwards [negative_near_neg_one, base_positive_near_neg_one] with v hv hb
    have hneg : 0 < -v := neg_pos.mpr hv
    real_defined [CoverageReading.real, r, rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAsPrinted,
      rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewriting, witness005,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, splitIntegerWitness,
      HeadInterpretation.none, Function.update, hneg, hv.ne, hb, Real.rpow_two, Real.rpow_one]
    exact ⟨Or.inr ⟨2, by norm_num⟩, Or.inr ⟨1, by norm_num⟩⟩

/-- Take `c=-1`, `m=p=1/2`, `a=j=2`, and `b=n=1`. The written
negative-integer selector is `-1`. Near `x=-1` the scaled monomial and
`2x²+x` have positive bases, but the residual requires the real square
root of a negative coordinate. -/
theorem rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAsPrinted.heads .real := by
  let r := rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAsPrinted
  intro h
  have hh := h.2 splitIntegerWitness (by simp [rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl witness005 (-1)
    written005_instance.1 written005_instance.2 ("I1", r.integrals[0]!.2) (by simp [r,
      rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAsPrinted,
      rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewriting]) ?_ hh
  · real_defined [CoverageReading.real, r, rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAsPrinted,
      rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewriting, witness005,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, splitIntegerWitness,
      HeadInterpretation.none, Function.update, half_not_int]

/-- The source selectors for the half-integral binomial order. -/
def rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAsPrinted : CalculusRule :=
  { rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewriting with
    id := rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewriting.id ++ "AsPrinted"
    conditions := [negativeScaleSplitIntegerCondition, .int (.app2 .add (.var "p") (.pow (.int 2) (.int (-1)))),
      .ne (.var "n") (.var "j"), .eq (.app2 .add (.app2 .add (.var "m")
        (.app2 .mul (.var "j") (.var "p"))) (.int 1)) (.int 0)] }

def rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAsPrinted.heads : List HeadSemantics := []

private noncomputable def witness019 (s : String) : ℝ :=
  if s = "c" then -1 else if s = "b" ∨ s = "n" then 2 else
    if s = "m" then 1 / 2 else if s = "p" then -3 / 2 else 1

private theorem written019_instance :
    (CoverageReading.real splitIntegerWitness).SourceAt rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAsPrinted witness019 (-1) := by
  let r := rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAsPrinted
  change (CoverageReading.real splitIntegerWitness).SourceAt r witness019 (-1)
  refine ⟨?_, ?_⟩
  · real_defined [CoverageReading.real, r, rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAsPrinted,
      negativeScaleSplitIntegerCondition, witness019, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, splitIntegerWitness, HeadInterpretation.none, intValue?_eq_some_iff]
    simp [DefinedArgumentsWithPowers, DefinedWithPowers]
  · filter_upwards [negative_near_neg_one, base_positive_near_neg_one] with v hv hb
    have hneg : 0 < -v := neg_pos.mpr hv
    have hb' : 0 < v + 2 * v ^ 2 := by simpa [add_comm] using hb
    real_defined [CoverageReading.real, r, rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAsPrinted,
      rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewriting, witness019,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, splitIntegerWitness,
      HeadInterpretation.none, Function.update, hneg, hv.ne, hb', Real.rpow_two, Real.rpow_one]
    exact ⟨Or.inr ⟨1, by norm_num⟩, Or.inr ⟨2, by norm_num⟩⟩

/-- Take `c=-1`, `m=1/2`, `p=-3/2`, `a=j=1`, and `b=n=2`. Both
written order tests hold. Near `x=-1` the scaled monomial and `x+2x²`
have positive bases, but the residual requires the real square root of
a negative coordinate. -/
theorem rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAsPrinted.heads .real := by
  let r := rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAsPrinted
  intro h
  have hh := h.2 splitIntegerWitness (by simp [rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl witness019 (-1)
    written019_instance.1 written019_instance.2 ("I1", r.integrals[0]!.2) (by simp [r,
      rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAsPrinted,
      rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewriting]) ?_ hh
  · real_defined [CoverageReading.real, r, rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAsPrinted,
      rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewriting, witness019,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, splitIntegerWitness,
      HeadInterpretation.none, Function.update, half_not_int]

def negativeScaleAbsoluteResidual : Expr := .app2 .mul absoluteMonomialFactor negativeScaleBinomialBasePower

/-- Keep the source power and use the magnitude in the residual. -/
def rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio : CalculusRule :=
  { rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewriting with
    id := rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewriting.id ++ "AbsoluteMonomialRatio"
    conditions := []
    result := .app2 .mul (absoluteMonomialCoefficient "c") (.var "I1")
    integrals := [("I1", negativeScaleAbsoluteResidual)] }

def rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads
      rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewriting)
    (scale := "c") (B := [negativeScaleBinomialBasePower]) (by decide) (by decide) (by decide) (by decide)

def rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio : CalculusRule :=
  { rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewriting with
    id := rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewriting.id ++ "AbsoluteMonomialRatio"
    conditions := []
    result := .app2 .mul (absoluteMonomialCoefficient "c") (.var "I1")
    integrals := [("I1", negativeScaleAbsoluteResidual)] }

def rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads
      rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewriting)
    (scale := "c") (B := [negativeScaleBinomialBasePower]) (by decide) (by decide) (by decide) (by decide)

/-- The magnitude case applies everywhere the written rule has a source value. -/
theorem rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAsPrinted [] [rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio] .real := by
  refine ⟨by simp, ?_, ⟨splitIntegerWitness, witness005, -1, by simp [HeadInterpretation.Admits],
    written005_instance⟩, ?_⟩
  · intro variant hv
    have he : variant = rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio := by simpa using hv
    subst variant
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    exact ⟨rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio, by simp, by simp [rubi01_01_04_02Rule005XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio], h.2⟩

/-- The magnitude case applies everywhere the written rule has a source value. -/
theorem rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAsPrinted [] [rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio] .real := by
  refine ⟨by simp, ?_, ⟨splitIntegerWitness, witness019, -1, by simp [HeadInterpretation.Admits],
    written019_instance⟩, ?_⟩
  · intro variant hv
    have he : variant = rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio := by simpa using hv
    subst variant
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    exact ⟨rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio, by simp, by simp [rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingAbsoluteMonomialRatio], h.2⟩

/-- Restore the release selectors, with `IntPart` represented by an
arbitrary integer split, and without the added guard on the scale. -/
def rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingAsWritten : CalculusRule :=
  { rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewriting with
    id := rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewriting.id ++ "AsWritten"
    conditions := [.int (.fn "k" (.args [(.var "m")])), .nint (.var "n"),
      .nint (.var "p"), .ne (.var "n") (.var "j"),
      .int (.app2 .div (.var "j") (.var "n")),
      .ne (.var "m") (.int (-1)), .int (.app2 .div (.var "n") (.app2 .add (.var "m") (.int 1)))] }

def rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingAsWritten.heads : List HeadSemantics := []

/-- The written noninteger coordinate order forces `x>0` on the source.
The printed scaled monomial then supplies the old sign guard itself. -/
theorem rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingAsWritten_holds_real :
    rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingAsWritten.HoldsForAllExponentsWithHeads
      rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingAsWritten.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingAsWritten.heads], fun E hE => ?_⟩
  intro env hc t ht
  have hp := ht.self_of_nhds
  have hold := (rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewriting_holds_real).2 E
    (show E.Admits HeadSemantics.real rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewriting.heads from by
      simpa [rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewriting.heads, rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingAsWritten.heads] using hE)
  refine hold env ?_ t ht
  simp [rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingAsWritten, rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    Function.update, intValue?_eq_some_iff] at hc hp ⊢
  have hsv := signed_scale_from_noninteger_coordinate_order E (c := env "c") (x := t) (m := env "m")
    (n := env "n") (by tauto) hp.2.1.2 hp.1
  tauto

end OSR.Rubi
