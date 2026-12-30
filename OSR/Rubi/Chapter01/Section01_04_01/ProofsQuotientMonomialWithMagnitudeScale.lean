module

public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Toolkit.AbsoluteMonomialNormalization
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- Keep the published integrality test and the literal numerator `(c x)^m`. -/
def rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted : CalculusRule :=
  { rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting with
    id := rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:11"
    conditions := rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting.conditions.take 1 }

def rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted.heads : List HeadSemantics := []

private def differentScales (s : String) : ℝ := if s = "a" ∨ s = "c" then 2 else 1

private theorem near_one_pos : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds (by norm_num)

private theorem monomial_quotient_written_source (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted differentScales 1 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted, rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting, List.take_succ_cons, List.take_zero, List.mem_singleton] at hc
    subst c
    real_defined [CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, differentScales, intValue?_eq_some_iff]
  · filter_upwards [near_one_pos] with v hv
    have hp : 0 < 2 + v := by positivity
    real_defined [CoverageReading.real, rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted, rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, differentScales, hv, hv.ne', hp, hp.ne', Real.rpow_one, Real.rpow_neg_one]

/-- At `a=c=2` with all remaining parameters one, the quotient weight is one.
The written scale is `c=2` instead of `f=1`, so the displayed slope is twice the source. -/
theorem rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted_not_holds_real :
    ¬ rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted.heads .real := by
  intro h
  let E : HeadInterpretation ℝ := .none
  have state := monomial_quotient_written_source E
  have H := h.2 E (by simp [rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted.heads, HeadInterpretation.Admits])
  have D := H differentScales state.1 1 state.2
  have hΦ : HasDerivAt (fun v : ℝ => v) 1 1 := hasDerivAt_id' 1
  have H1 := D.2 (fun _ v => v) (by
    real_defined [rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted, rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting, CoverageReading.real, differentScales,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Real.rpow_one, Real.rpow_neg_one]
    exact hΦ)
  have H2 : HasDerivAt (fun v : ℝ => 2 * v) 1 1 := by
    real_defined [rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted, rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting, CoverageReading.real, differentScales,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      assignmentWithIntegralValues, Real.rpow_one, Real.rpow_neg_one] at H1
    exact H1.2.congr_of_eventuallyEq (near_one_pos.mono fun v hv => by field_simp [hv.ne'])
  have eq := H2.unique (hΦ.const_mul 2)
  norm_num at eq

/-- Retain the actual scale `f` and use a residual monomial powered on `|x|`. -/
def rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAbsoluteMonomialRatio : CalculusRule :=
  { absoluteMonomialRewrite rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted "f"
    (.app2 .mul absoluteMonomialFactor (.pow (.app2 .mul
      (.app2 .mul (.var "e") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))
      (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.var "p"))) with
    id := rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting.id ++ "AbsoluteMonomialRatio"
    legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:11" }

def rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted) (scale := "f")
    (B := (factorsOfProduct rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted.body).tail)
    (by decide) (by decide) (by decide) (by decide)

/-- The corrected magnitude normalization covers all real source neighborhoods. -/
theorem rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted_covered_by_variants_real :
    rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted.CoveredByVariants rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted.heads [rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAbsoluteMonomialRatio] .real := by
  refine ⟨by simp, ?_, ⟨HeadInterpretation.none, differentScales, 1, ?_, monomial_quotient_written_source _⟩, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · simp [rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAsPrinted.heads, HeadInterpretation.Admits]
  · intro E _ env t h
    exact ⟨rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAbsoluteMonomialRatio, List.mem_singleton_self _, by simp [rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingAbsoluteMonomialRatio, absoluteMonomialRewrite], h.2⟩

end OSR.Rubi
