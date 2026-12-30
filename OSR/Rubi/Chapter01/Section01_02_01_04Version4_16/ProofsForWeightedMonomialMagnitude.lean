module

public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedLocallyConstantFactor
public import OSR.Toolkit.RealMonomialMagnitude
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section


/-! # Scaled monomial powers with intact affine and quadratic weights

The magnitude split changes only the scaled monomial. In particular it
leaves the affine inverse inside the residual, instead of introducing
a removable pole by rationalizing that factor.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample OSR.Toolkit.RealMonomialMagnitude

/-- Keep the written mathematical selectors without the proof-only exclusion. -/
def rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:107"
    conditions := [.ne realMonomialFirstResultant (z 0), .int (v "m"), .gt (z 0) (v "m"), .nint (v "p"), .nint (v "n")]
    excluded := []
    offCutComplex := [] }

/-- Extract the magnitude of the scale without changing the original integrand. -/
def rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingByRealMagnitude : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.id ++ "ByRealMagnitude"
    conditions := tests "n"
    result := result "g" "n"
    integrals := [("I1", mul (mul (normalized "n") affineWeight) binomialWeight)]
    excluded := []
    offCutComplex := [] }

theorem rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingByRealMagnitude_holds_real : rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingByRealMagnitude.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds_product affineWeight binomialWeight "g" "n" (by decide) (by decide) (by decide) (by decide) (by decide))

private def weightedWitness (s : String) : ℝ :=
  if s = "g" ∨ s = "m" then -1 else if s = "e" then 0
  else if s = "p" ∨ s = "n" then 1/2 else if s = "d" then 2 else 1

/-- The order in the square-root selector, of either sign, is nonintegral. -/
private theorem nonintegral_of_square_order {u : ℝ} (h : u^2 = 4⁻¹) (k : ℤ) : u ≠ k := by
  rintro rfl
  have h₁ : ((4*k^2 : ℤ) : ℝ) = 1 := by push_cast; nlinarith
  have h₂ : (4*k^2 : ℤ) = 1 := by exact_mod_cast h₁
  omega

private theorem half_ne_int (k : ℤ) : (1/2 : ℝ) ≠ k :=
  nonintegral_of_square_order (by norm_num) k

private theorem positive_radicand : ∀ᶠ t : ℝ in 𝓝 (-1), 0 < -t ∧ 0 < 1+t^2 := by
  filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
  exact ⟨neg_pos.mpr ht, by positivity⟩

local macro "read_witness" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    FieldInterpretation.real, intValue?_eq_some_iff, List.head!, realMonomialFirstResultant, realMonomialDiscriminant,
    v, z, squareExpr, inv, add, mul, half_ne_int])

/-- The printed coefficient is undefined at an interior point of the written source. -/
theorem rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted_not_holds_real : ¬ rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted) rfl ?_ weightedWitness (-1) ?_ ?_ ?_
  · intro i hi
    simp only [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · read_witness [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, weightedWitness]
  · filter_upwards [positive_radicand] with t ⟨ht, hq⟩
    read_witness [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, weightedWitness, ht, hq, ht.ne', hq.ne']
  · intro Φ
    read_witness [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, weightedWitness, assignmentWithIntegralValues]

/-- The magnitude split imposes no further guard on the written source. -/
theorem rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted [] [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingByRealMagnitude] .real := by
  refine ⟨by simp, ?_, ⟨.none, weightedWitness, -1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_witness [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, weightedWitness]
  · filter_upwards [positive_radicand] with t ⟨ht, hq⟩
    read_witness [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, weightedWitness, ht, hq, ht.ne', hq.ne']
  · intro E _ env t ht
    refine ⟨rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingByRealMagnitude, by simp, ?_, ht.2⟩
    intro cond hc
    simp only [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingByRealMagnitude, tests, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst cond
    exact ht.1 (.nint (v "n")) (by simp [rubi01_02_01_04Version4_16Rule107XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted])


end OSR.Rubi
