module

public import OSR.Rubi.Chapter01.Section01_02_03_04.RefutationsOfRealScaleExtractionAcrossSigns
public import OSR.Toolkit.CombinedScale
public import OSR.Toolkit.RealMonomialMagnitude
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample

@[expose] public section

/-! # Signed and magnitude extraction for weighted monomials

Only the monomial at the left of the product changes. Integral orders
allow extraction with the sign; for the other orders the defined source
power forces `f*x > 0`, so the two magnitudes can be separated without a
sign hypothesis on the scale. The other powered factors remain intact.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.RealMonomialMagnitude (v add mul x mono normalized)

namespace WeightedMonomialScale

abbrev power (a : Expr) (p : String) := Expr.pow a (v p)
abbrev earlyWeight := power (mul (v "e") (power x "n")) "q"
abbrev ordinaryWeight := power (add (v "d") (mul (v "e") (power x "n"))) "q"
abbrev inverseWeight := power (add (v "d") (mul (v "e") (power x "mn"))) "q"
abbrev binomialTail := power (add (v "a") (mul (v "c") (power x "n2"))) "p"
abbrev fullTail := power (add (add (v "a") (mul (v "b") (power x "n"))) (mul (v "c") (power x "n2"))) "p"
abbrev mixedTail := power (add (add (v "a") (mul (v "b") (power x "mn"))) (mul (v "c") (power x "n"))) "p"

def signed (r : CalculusRule) (U V : Expr) : CalculusRule :=
  { r with
    id := r.id.replace "AsWritten" "BySignedScale"
    conditions := [combinedScaleCondition "f"]
    result := mul (combinedScaleCoefficient "f") (v "I1")
    integrals := [("I1", mul (mul combinedScaleResidual U) V)]
    offCutComplex := [] }

def magnitudes (r : CalculusRule) (U V : Expr) : CalculusRule :=
  { r with
    id := r.id.replace "AsWritten" "ByRealMagnitudes"
    conditions := RealMonomialMagnitude.tests "m"
    result := RealMonomialMagnitude.result "f" "m"
    integrals := [("I1", mul (mul (normalized "m") U) V)]
    offCutComplex := [] }

private theorem signed_reduction (U V : Expr) :
    ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
      [combinedScaleCondition "f"] (mul (mul (mono "f" "m") U) V)
      (mul (combinedScaleCoefficient "f") (v "I1"))
      [("I1", mul (mul combinedScaleResidual U) V)] :=
  real_combined_scale .none "f" (by decide) (by decide) (factorsOfProduct U ++ factorsOfProduct V)
    (by simp [mul, mono, factorsOfProduct, List.append_assoc, combinedScaleSource])
    (by simp [mul, factorsOfProduct, List.append_assoc, combinedScaleResidual])

private theorem covers {r : CalculusRule} {U V : Expr}
    (hr : r.offCutReal = [] ∧ r.excluded = [])
    (sample : ∃ (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ),
      E.Admits HeadSemantics.real [] ∧ (CoverageReading.real E).SourceAt r env t) :
    r.CoveredByVariants [] [signed r U V, magnitudes r U V] .real := by
  refine ⟨by simp, ?_, sample, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    by_cases hi : ∃ j : ℤ, env "m" = j
    · refine ⟨signed r U V, by simp, ?_, ?_⟩
      · intro cond hcond
        simp only [signed, List.mem_singleton] at hcond
        subst cond
        left
        refine ⟨trivial, ?_⟩
        simpa [v, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
          intValue?_eq_some_iff] using hi
      · simpa only [CoverageReading.real, signed, hr.1, hr.2, undefinedOnBranchCutsOf, undefinedAtZerosOf] using h.2
    · refine ⟨magnitudes r U V, by simp, ?_, ?_⟩
      · intro cond hcond
        simp only [magnitudes, RealMonomialMagnitude.tests, List.mem_singleton] at hcond
        subst cond
        refine ⟨trivial, ?_⟩
        simpa [v, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
          intValue?_eq_some_iff] using hi
      · simpa only [CoverageReading.real, magnitudes, hr.1, hr.2, undefinedOnBranchCutsOf, undefinedAtZerosOf] using h.2

private noncomputable def witness (z : String) : ℝ :=
  if z = "m" then 1/2 else if z = "n" ∨ z = "mn" ∨ z = "n2" then 0 else 1

private theorem half_not_integer : ¬ ∃ j : ℤ, (1 / 2 : ℝ) = j := by
  rintro ⟨j, hj⟩
  have h : (2 : ℝ) * j = 1 := by linarith
  have h' : 2 * j = (1 : ℤ) := by exact_mod_cast h
  omega

open OSR.FractionalPower.RealCounterexample in
private theorem sample (late tri : Bool) :
    (CoverageReading.real .none).SourceAt (WrittenMonomialExtractionAtNegativeScale.asPrinted late tri) witness 1 := by
  open WrittenMonomialExtractionAtNegativeScale in
  cases late <;> cases tri <;> constructor
  all_goals first
  | (intro cond hc
     simp [asPrinted, source, r5, r6, r111, r114] at hc
     first | subst cond | rcases hc with rfl | rfl
     all_goals norm_num [CoverageReading.real, WrittenMonomialExtractionAtNegativeScale.v, z, mult,
       ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
       FieldInterpretation.real, intValue?_eq_some_iff, witness, half_not_integer])
  | (filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
     change 0 < t at ht
     real_defined [CoverageReading.real, asPrinted, source, r5, r6, r111, r114,
       rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting,
       rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting,
       rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting,
       rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting,
       witness, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
       PowerExtension.realWithHeads, Function.update, ht, ht.ne', Real.rpow_zero])

end WeightedMonomialScale

open WeightedMonomialScale

/-- The same written rule and witness, registered with the coverage proof. -/
def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsWritten : CalculusRule :=
  { rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsPrinted with id := rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsPrinted.id.replace "AsPrinted" "AsWritten" }

def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsWritten.heads : List HeadSemantics := []

/-- At `f=x=-1` and `m=1/2` the source is locally defined, but the printed residual requires a real square root of `x`. -/
theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsWritten_not_holds_real :
    ¬ rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsWritten.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsWritten.heads .real :=
  rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsPrinted_not_holds_real

def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingBySignedScale : CalculusRule :=
  WeightedMonomialScale.signed rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsWritten earlyWeight fullTail

theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingBySignedScale_holds_real :
    rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingBySignedScale.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (signed_reduction earlyWeight fullTail)

def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingByRealMagnitudes : CalculusRule :=
  WeightedMonomialScale.magnitudes rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsWritten earlyWeight fullTail

theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingByRealMagnitudes_holds_real :
    rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingByRealMagnitudes.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (RealMonomialMagnitude.holds_product earlyWeight fullTail "f" "m"
    (by decide) (by decide) (by decide) (by decide) (by decide))

/-- The same written rule and witness, registered with the coverage proof. -/
def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsWritten : CalculusRule :=
  { rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsPrinted with id := rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsPrinted.id.replace "AsPrinted" "AsWritten" }

def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsWritten.heads : List HeadSemantics := []

/-- At `f=x=-1` and `m=1/2` the source is locally defined, but the printed residual requires a real square root of `x`. -/
theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsWritten_not_holds_real :
    ¬ rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsWritten.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsWritten.heads .real :=
  rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsPrinted_not_holds_real

def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingBySignedScale : CalculusRule :=
  WeightedMonomialScale.signed rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsWritten earlyWeight binomialTail

theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingBySignedScale_holds_real :
    rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingBySignedScale.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (signed_reduction earlyWeight binomialTail)

def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingByRealMagnitudes : CalculusRule :=
  WeightedMonomialScale.magnitudes rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsWritten earlyWeight binomialTail

theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingByRealMagnitudes_holds_real :
    rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingByRealMagnitudes.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (RealMonomialMagnitude.holds_product earlyWeight binomialTail "f" "m"
    (by decide) (by decide) (by decide) (by decide) (by decide))

/-- The same written rule and witness, registered with the coverage proof. -/
def rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsWritten : CalculusRule :=
  { rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsPrinted with id := rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsPrinted.id.replace "AsPrinted" "AsWritten" }

def rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsWritten.heads : List HeadSemantics := []

/-- At `f=x=-1` and `m=1/2` the source is locally defined, but the printed residual requires a real square root of `x`. -/
theorem rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsWritten_not_holds_real :
    ¬ rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsWritten.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsWritten.heads .real :=
  rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsPrinted_not_holds_real

def rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingBySignedScale : CalculusRule :=
  WeightedMonomialScale.signed rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsWritten inverseWeight binomialTail

theorem rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingBySignedScale_holds_real :
    rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingBySignedScale.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (signed_reduction inverseWeight binomialTail)

def rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingByRealMagnitudes : CalculusRule :=
  WeightedMonomialScale.magnitudes rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsWritten inverseWeight binomialTail

theorem rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingByRealMagnitudes_holds_real :
    rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingByRealMagnitudes.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (RealMonomialMagnitude.holds_product inverseWeight binomialTail "f" "m"
    (by decide) (by decide) (by decide) (by decide) (by decide))

/-- The same written rule and witness, registered with the coverage proof. -/
def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsWritten : CalculusRule :=
  { rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsPrinted with id := rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsPrinted.id.replace "AsPrinted" "AsWritten" }

def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsWritten.heads : List HeadSemantics := []

/-- At `f=x=-1` and `m=1/2` the source is locally defined, but the printed residual requires a real square root of `x`. -/
theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsWritten_not_holds_real :
    ¬ rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsWritten.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsWritten.heads .real :=
  rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsPrinted_not_holds_real

def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingBySignedScale : CalculusRule :=
  WeightedMonomialScale.signed rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsWritten ordinaryWeight mixedTail

theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingBySignedScale_holds_real :
    rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingBySignedScale.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (signed_reduction ordinaryWeight mixedTail)

def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingByRealMagnitudes : CalculusRule :=
  WeightedMonomialScale.magnitudes rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsWritten ordinaryWeight mixedTail

theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingByRealMagnitudes_holds_real :
    rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingByRealMagnitudes.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (RealMonomialMagnitude.holds_product ordinaryWeight mixedTail "f" "m"
    (by decide) (by decide) (by decide) (by decide) (by decide))

theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsWritten_covered_by_variants_real :
    rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsWritten.CoveredByVariants [] [rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingBySignedScale, rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingByRealMagnitudes] .real :=
  covers ⟨rfl, rfl⟩ ⟨.none, witness, 1, by simp [HeadInterpretation.Admits], sample false true⟩

theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsWritten_covered_by_variants_real :
    rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsWritten.CoveredByVariants [] [rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingBySignedScale, rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingByRealMagnitudes] .real :=
  covers ⟨rfl, rfl⟩ ⟨.none, witness, 1, by simp [HeadInterpretation.Admits], sample false false⟩

theorem rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsWritten_covered_by_variants_real :
    rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsWritten.CoveredByVariants [] [rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingBySignedScale, rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingByRealMagnitudes] .real :=
  covers ⟨rfl, rfl⟩ ⟨.none, witness, 1, by simp [HeadInterpretation.Admits], sample true false⟩

theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsWritten_covered_by_variants_real :
    rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsWritten.CoveredByVariants [] [rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingBySignedScale, rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingByRealMagnitudes] .real :=
  covers ⟨rfl, rfl⟩ ⟨.none, witness, 1, by simp [HeadInterpretation.Admits], sample true true⟩

end OSR.Rubi
