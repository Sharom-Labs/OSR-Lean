module

public import OSR.Rubi.Chapter01.Section01_03_03Version4_16.StatedLocallyConstantFactor
public import OSR.Toolkit.AbsoluteMonomialNormalization
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

abbrev ratioOfOrdersLogTwo : Expr := .app2 .mul
  (.app1 .ln (.app2 .mul (.var "nn") (.pow (.var "n") (.int (-1)))))
  (.pow (.app1 .ln (.int 2)) (.int (-1)))

/-- Keep the nonintegral outer order, negative integral inner order and positive integral base-two log test. -/
def rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted : CalculusRule :=
  { rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting with
    id := rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:47"
    conditions := [.nint (.var "p"), .int (.var "q"), .gt (.int 0) (.var "q"),
      .int ratioOfOrdersLogTwo, .gt ratioOfOrdersLogTwo (.int 0)]
    excluded := [], offCutComplex := [] }

def rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads : List HeadSemantics := []

private def negativeScale (s : String) : ℝ :=
  if s = "m" ∨ s = "p" then 1 / 2 else if s = "e" ∨ s = "q" then -1 else
  if s = "c" then 3 else if s = "a" ∨ s = "nn" then 2 else 1

private theorem half_not_integer : ∀ j : ℤ, (1 / 2 : ℝ) ≠ j := by
  intro j h
  have h0 : (0 : ℤ) < j := by exact_mod_cast (show (0 : ℝ) < j by linarith)
  have h1 : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
  omega

private theorem z1 : ∃ j : ℤ, (1 : ℝ) = j := ⟨1, by norm_num⟩
private theorem z2 : ∃ j : ℤ, (2 : ℝ) = j := ⟨2, by norm_num⟩
private theorem zm1 : ∃ j : ℤ, (-1 : ℝ) = j := ⟨-1, by norm_num⟩

private theorem two_binomial_written_source (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted negativeScale (-1) := by
  refine ⟨?_, ?_⟩
  · have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog0 := hlog.ne'
    intro c hc
    simp only [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        negativeScale, ratioOfOrdersLogTwo, FieldInterpretation.real, hlog, hlog0, half_not_integer, z1, zm1, zpow_neg_one]
    all_goals simp [intValue?_eq_some_iff, Real.rpow_neg_one, hlog, hlog0, half_not_integer, z1]
    simpa [one_div] using half_not_integer
  · have hg : ∀ᶠ v in 𝓝 (-1 : ℝ), 0 < 3 + v :=
      (show ContinuousAt (fun v : ℝ => 3 + v) (-1) by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hg, gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with v hg hv
    have hneg := neg_pos.mpr hv
    have hv0 := ne_of_lt hv
    have hb : 0 < 2 + v ^ (2 : ℕ) := by positivity
    real_defined [CoverageReading.real, rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, negativeScale, Real.rpow_one, Real.rpow_two, hg, hb, hneg, hv, hv0, z1, z2, zm1]

/-- The published selectors hold at `n=1, nn=2, q=-1, p=m=1/2` and `x=e=-1`.
The source's scaled base is positive, while the written residual uses a half-power of negative `x`. -/
theorem rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads .real := by
  intro h
  have hr := h.2 HeadInterpretation.none (by simp [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads, HeadInterpretation.Admits])
  let R := rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := R) rfl negativeScale (-1)
    (two_binomial_written_source _).1 (two_binomial_written_source _).2
    ("I1", R.integrals[0]!.2) (by simp [R, rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting]) ?_ hr
  real_defined [R, CoverageReading.real, rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, negativeScale, Real.rpow_one, Real.rpow_two, half_not_integer, z1, z2, zm1]

/-- Cancel the manufactured conjugate denominator and replace only the scaled monomial in the residual. -/
def rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio : CalculusRule :=
  { absoluteMonomialRewrite rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted "e"
      (.app2 .mul (.app2 .mul absoluteMonomialFactor
        (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
        (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "nn")))) (.var "p"))) with
    id := rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.id ++ "AbsoluteMonomialRatio"
    legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:47" }

def rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted) (scale := "e")
    (B := (factorsOfProduct rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted.body).tail)
    (by decide) (by decide) (by decide) (by decide)

/-- The magnitude residual works throughout the written real source. -/
theorem rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted_covered_by_variants_real :
    rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted.CoveredByVariants rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio] .real := by
  refine ⟨by simp, ?_, ⟨HeadInterpretation.none, negativeScale, -1, ?_, two_binomial_written_source _⟩, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · simp [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads, HeadInterpretation.Admits]
  · intro E _ env t h
    exact ⟨rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio, List.mem_singleton_self _, by simp [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio, absoluteMonomialRewrite], h.2⟩

end OSR.Rubi
