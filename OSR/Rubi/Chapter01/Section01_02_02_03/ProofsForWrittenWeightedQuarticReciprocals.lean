module

public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To027OfQuadraticBinomialPowerTimesOrOverQuartic
public import OSR.Toolkit.AffineDegreeDropReciprocal
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsWithPrincipalValues
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The completed square and the actual affine degree

The nonzero discriminant is still compatible with the vanishing of the
quadratic coefficient in the reciprocal coordinate. The affine case
normalizes by its slope; neither case edits the source integrand.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample
open scoped OSR.Toolkit.WrittenReciprocalCharts

open OSR.Toolkit.CompletedSquareReciprocal
open OSR.Toolkit.AffineDegreeDropReciprocal (hasDiscriminant tests normalized lower covers_real)

local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
abbrev writtenQuarticBinomialWeight := Expr.pow (Expr.app2 .add (.var "d") (Expr.app2 .mul (.var "e") quarticY)) (.var "q")

private noncomputable def witness (s : String) : ℝ :=
  if s = "q" then 1/2 else 1

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, witness, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Expr.closed, Expr.variesWith, Expr.varList,
    CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, Real.rpow_natCast,
    real_pow_ne_zero, real_pow_pos, real_powDefined_iff, intValue?_eq_some_iff, Function.update,
    hasDiscriminant, AffineDegreeDropReciprocal.discriminant, doubleOrder, a, b, c] $loc)

/-- The written selectors do not add nonzero coefficient tests. -/
def rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten : CalculusRule :=
  { rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion with
    id := "integration.rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten"
    conditions := rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion.conditions.take 3 }

/-- When the leading coefficient vanishes, normalize the affine denominator by its slope. -/
def rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByAffineDegreeDrop : CalculusRule :=
  { rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten with
    id := "integration.rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByAffineDegreeDrop"
    conditions := tests
    result := .var "I1"
    integrals := [("I1", writtenQuarticBinomialWeight *ₑ normalized quarticY)] }

theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByAffineDegreeDrop_holds_real : rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByAffineDegreeDrop.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (lower InterpretationLaws.real writtenQuarticBinomialWeight quarticY quarticY₂)

/-- Completing the square does not require the discriminant to be positive. -/
def rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare : CalculusRule :=
  { rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten with
    id := rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion.id ++ "ByCompletingTheSquare"
    conditions := quarticTests
    result := .var "I1"
    integrals := [("I1", writtenQuarticBinomialWeight *ₑ normalizedReciprocal quarticY)] }

theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare_holds_real :
    rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (quartic_reduction InterpretationLaws.real writtenQuarticBinomialWeight)

/-- A witness for the literal source domain. Every displayed coefficient
is one, so `b²-4ac=-3` and the source denominator is positive on a
positive neighborhood of one. That neighborhood also supplies the
real source power, regardless of the constant root in the residual.
The domain witness is shared by the counterexample and the coverage
statement, rather than relying on the nonempty variant domain. -/
private theorem written_sample : (CoverageReading.real .none).SourceAt rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten witness 1 := by
  constructor
  · intro cond hc
    simp [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion] at hc
    rcases hc with rfl | rfl | rfl <;> read_chart [witness] at ⊢
    intro k hk
    have h : (↑(2 * k) : ℝ) = 1 := by push_cast; linarith
    exact (show 2 * k ≠ 1 by omega) (Int.cast_injective (α := ℝ) (show (↑(2 * k) : ℝ) = ↑(1 : ℤ) by simpa only [Int.cast_one] using h))
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    read_chart [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion, hv, hv.ne',
      show 0 < 1+v^2 by positivity, show 0 < 1+v^2+v^4 by positivity] at ⊢

/-- On the written range the first residual can take the real square root of −3. -/
theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten_not_holds_real : ¬ rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten) rfl witness 1
    written_sample.1 written_sample.2 (rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten.integrals.head!) List.mem_cons_self ?_
  read_chart [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsPrinted, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion, List.head!] at ⊢

/-- The genuine completed square and the affine case cover the written source.
For the genuine chart the nonzero quadratic coefficient is enough,
together with the original order relation if the exponent is symbolic.
In the affine chart, the written nonzero discriminant guarantees the
nonzero slope needed for normalization. No witness is used to justify
this implication at arbitrary source points. -/
theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten_covered_by_variants_real :
    rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten.CoveredByVariants [] [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByAffineDegreeDrop] .real :=
  covers_real (by simp [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion]) (by
    intro q h
    simp [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare, quarticTests, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten] at h ⊢
    exact Or.inl h) rfl ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    ⟨.none, witness, 1, by simp [HeadInterpretation.Admits], written_sample⟩

theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByAffineDegreeDrop_holds_complex :
    rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByAffineDegreeDrop.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun _ h0 h1 =>
    lower (InterpretationLaws.turned_of_pos _ h0 h1) writtenQuarticBinomialWeight quarticY quarticY₂

theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare_holds_complex :
    rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun _ h0 h1 =>
    quartic_reduction (InterpretationLaws.turned_of_pos _ h0 h1) writtenQuarticBinomialWeight

private noncomputable def affineWitness (s : String) : ℂ :=
  if s = "a" ∨ s = "c" then 0 else if s = "q" then 1/2 else 1

private theorem affine_sample : (CoverageReading.complex .none).SourceAt rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten affineWitness 1 := by
  constructor
  · intro cond hc
    simp [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion] at hc
    rcases hc with rfl | rfl | rfl <;> read_written_reciprocal_quartic [affineWitness]
    intro k hk
    have hr := congrArg Complex.re hk
    have h : (↑(2 * k) : ℝ) = 1 := by
      norm_num at hr
      push_cast
      linarith
    exact (show 2 * k ≠ 1 by omega) (Int.cast_injective (α := ℝ)
      (show (↑(2 * k) : ℝ) = ↑(1 : ℤ) by simpa only [Int.cast_one] using h))
  · have hn : ContinuousAt (fun t : ℂ => 1 + t^2) 1 := by fun_prop
    have hs := hn.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num : (1 + (1 : ℂ)^2) ∈ Complex.slitPlane))
    filter_upwards [hs, eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with t ht ht0
    read_written_reciprocal_quartic [affineWitness, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion, ht, ht0]
    exact Or.inl ht

/-- A nonzero discriminant does not prevent either split denominator from
vanishing identically when the leading coefficient is zero. -/
theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten_not_holds_complex :
    ¬ rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten) rfl affineWitness 1
    affine_sample.1 affine_sample.2 (rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten.integrals.head!) List.mem_cons_self ?_
  read_written_reciprocal_quartic [affineWitness, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion, List.head!, PrincipalDomain.complex,
    ComplexFunctions.sqrt, Complex.one_mem_slitPlane]

theorem rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten_covered_by_variants_complex :
    rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten.CoveredByVariants [] [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByAffineDegreeDrop] .complex := by
  refine ⟨by simp, ?_, ⟨.none, affineWitness, 1, by simp [HeadInterpretation.Admits], affine_sample⟩, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _ env x h
    have hD := (h.1 hasDiscriminant (by simp [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionAsWritten, rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansion, hasDiscriminant, AffineDegreeDropReciprocal.discriminant])).2.2
    by_cases hc : env "c" = 0
    · have hb : env "b" ≠ 0 := by
        intro hz
        exact hD (by simp [hasDiscriminant, AffineDegreeDropReciprocal.discriminant, evalWithPowers,
          (InterpretationLaws.complexWithHeads E).pow.pow_two, a, b, c, hc, hz])
      refine ⟨rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByAffineDegreeDrop, by simp, ?_, h.2⟩
      intro cond hcond
      simp [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByAffineDegreeDrop, tests] at hcond
      rcases hcond with rfl | rfl
      · read_written_reciprocal_quartic [AffineDegreeDropReciprocal.zeroLeading, hc]
      · read_written_reciprocal_quartic [AffineDegreeDropReciprocal.nonzeroLinear, hb]
    · refine ⟨rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare, by simp, ?_, h.2⟩
      intro cond hcond
      simp [rubi01_02_02_03Rule026QuadraticBinomialPowerOverQuarticTrinomialExpansionByCompletingTheSquare, quarticTests] at hcond
      subst cond
      read_written_reciprocal_quartic [genuine, hc]

end OSR.Rubi
