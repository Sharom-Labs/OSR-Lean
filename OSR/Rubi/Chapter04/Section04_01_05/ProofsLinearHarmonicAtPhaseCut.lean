module

public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules007To008
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.WeightedDegreeReductions
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.Phase

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private abbrev a₀ : ℂ := -5 / 4
private abbrev b₀ : ℂ := 3 / 4 * Complex.I

private theorem radius_sq_one : a₀ ^ 2 + b₀ ^ 2 = 1 := by
  linear_combination (9 / 16 : ℂ) * Complex.I_sq

private theorem b₀_sq : b₀ ^ 2 = -(9 / 16 : ℂ) := by
  linear_combination (9 / 16 : ℂ) * Complex.I_sq

private theorem angle_undefined {E : HeadInterpretation ℂ}
    (hE : E.Admits HeadSemantics.complex [Heads.atan2]) :
    ¬ E.headDefined ⟨"rubi1", "Atan2"⟩ [a₀, b₀] := by
  intro hd
  have hh := hE Heads.atan2 (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.atan2] at hh
  have h := ((hh [a₀, b₀]).2.1 hd).2
  have hn : a₀ + Complex.I * b₀ = -2 := by
    linear_combination (3 / 4 : ℂ) * Complex.I_sq
  rw [Heads.complexRadius, radius_sq_one, ComplexFunctions.sqrt, Complex.one_cpow, hn, div_one] at h
  norm_num [Complex.mem_slitPlane_iff] at h

private def phaseCutEnv (s : String) : ℂ :=
  if s = "a" then a₀ else if s = "b" then b₀ else if s = "c" then (Real.pi : ℂ)
  else if s = "n" then 1 / 2 else 1

/-- Keep the printed phase rewrite without the defined-angle test. -/
def rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingAsPrinted : CalculusRule :=
  { rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting with
    id := "integration.rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingAsPrinted"
    conditions := rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting.conditions.take 3 }

def rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingAsPrinted.heads : List HeadSemantics := [Heads.atan2]

private theorem phase_cut_source (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).SourceAt rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingAsPrinted phaseCutEnv 0 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp [rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingAsPrinted, rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting] at hc
    rcases hc with rfl | rfl | rfl <;>
      complex_defined [CoverageReading.complex, phaseCutEnv, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
        Complex.cpow_natCast, radius_sq_one, b₀_sq, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]
  · have hF : Continuous (fun v : ℂ => a₀ * Complex.cos ((Real.pi : ℂ) + v) + b₀ * Complex.sin ((Real.pi : ℂ) + v)) := by fun_prop
    have hh : ∀ᶠ v : ℂ in 𝓝 0, (a₀ * Complex.cos ((Real.pi : ℂ) + v) + b₀ * Complex.sin ((Real.pi : ℂ) + v)) ∈ Complex.slitPlane :=
      hF.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds
        (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.cos_pi, Complex.sin_pi]))
    filter_upwards [hh] with v hv
    complex_defined [CoverageReading.complex, rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingAsPrinted, rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting, phaseCutEnv,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, hv]
    exact Or.inl (by simpa [a₀, neg_div] using hv)

/-- At `a=-5/4`, `b=3i/4`, `c=π`, `d=1`, `n=1/2`, and `x=0`, the harmonic
is positive but the normalized phase argument is `-2`, on the logarithmic cut. -/
theorem rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingAsPrinted_not_holds_complex :
    ¬ rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl phaseCutEnv (0 : ℂ)
    (phase_cut_source E).1 (phase_cut_source E).2 r.integrals[0] (by simp [r, rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingAsPrinted, rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting]) ?_ (h.2 E hE).2.2
  · have hb := angle_undefined hE
    complex_defined [CoverageReading.complex, r, rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingAsPrinted, rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting, phaseCutEnv, hb,
      ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, Expr.args, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads]
    exact fun h => (hb (by simpa [a₀, neg_div] using h)).elim

/-- A single Laurent polynomial replaces the phase-shifted cosine, with no inverse angle. -/
def linearHarmonicLaurentBase : Expr :=
  let i := .app2 .root (.int (-1)) (.int 2)
  let phase := .app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))
  let z := .app2 .mul phase i
  let bi := .app2 .mul (.var "b") i
  .app2 .mul (.pow (.int 2) (.int (-1)))
    (.app2 .add (.app2 .mul (.app2 .sub (.var "a") bi) (.app1 .exp z))
      (.app2 .mul (.app2 .add (.var "a") bi) (.app1 .exp (.app1 .neg z))))

private theorem sqrt_neg_one : ComplexFunctions.sqrt (-1) = Complex.I := by
  rw [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr one_ne_zero), Complex.log_neg_one]
  rw [show (Real.pi : ℂ) * Complex.I * (2 : ℂ)⁻¹ = ((Real.pi : ℂ) / 2) * Complex.I by ring,
    Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp

private theorem linear_harmonic_laurent_eval (env : String → ℂ) :
    evalWithPowers FieldInterpretation.complex PowerExtension.complex env linearHarmonicLaurentBase =
      env "a" * Complex.cos (env "c" + env "d" * env "x") + env "b" * Complex.sin (env "c" + env "d" * env "x") := by
  simp [linearHarmonicLaurentBase, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    Complex.cpow_neg_one, sqrt_neg_one]
  rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem linear_harmonic_laurent_defined (vs : List String) (env : String → ℂ) :
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex vs env linearHarmonicLaurentBase := by
  complex_defined [linearHarmonicLaurentBase, ComplexFunctions.sqrt, Expr.closed, List.any_nil]

/-- The Laurent rewrite preserves the original power base exactly, even on the phase cut. -/
def rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingInLaurentForm : CalculusRule :=
  { rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting with
    id := "integration.rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingInLaurentForm"
    conditions := []
    result := .var "I1"
    integrals := [("I1", .pow linearHarmonicLaurentBase (.var "n"))] }

theorem rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingInLaurentForm_holds_complex :
    rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingInLaurentForm.HoldsForAllExponents .complex := by
  intro env _ t hF
  have hEval (v : ℂ) : evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      (.pow linearHarmonicLaurentBase (.var "n")) =
      evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v) rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting.body := by
    simp only [rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting, evalWithPowers]
    rw [linear_harmonic_laurent_eval]
    rfl
  have hDef (v : ℂ) (hv : HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex
        rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingInLaurentForm.varyingVariables (Function.update env "x" v) rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting.body) :
      HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingInLaurentForm.varyingVariables
        (Function.update env "x" v) (.pow linearHarmonicLaurentBase (.var "n")) := by
    have hR := linear_harmonic_laurent_defined rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingInLaurentForm.varyingVariables (Function.update env "x" v)
    simp only [rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting, HasValueOffCuts, and_true, true_and] at hv ⊢
    rw [linear_harmonic_laurent_eval]
    simp (config := {decide := true}) only [rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingInLaurentForm,
      rubi04_01_05Rule007PowerOfLinearInCosAndSinRewriting, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, linearHarmonicLaurentBase, Expr.variesWith, Expr.varList,
      Expr.closed, evalWithPowers, FieldInterpretation.complex, true_and, and_true, false_and, false_or] at hv ⊢
    exact ⟨hR, hv⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · have hi' : i = ("I1", .pow linearHarmonicLaurentBase (.var "n")) := List.mem_singleton.1 hi
    subst i
    exact hF.mono hDef
  · have hd := hΦ ("I1", .pow linearHarmonicLaurentBase (.var "n")) (by simp [rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingInLaurentForm])
    have hd' : HasDerivAt (Φ "I1") (evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" t) (.pow linearHarmonicLaurentBase (.var "n"))) t := hd
    rw [hEval] at hd'
    exact ⟨.of_forall fun _ => trivial, hd'⟩

/-- No parameter or local source point is lost by using the Laurent polynomial. -/
theorem rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingAsPrinted_covered_by_variants_complex :
    rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingAsPrinted.CoveredByVariants rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingAsPrinted.heads [rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingInLaurentForm] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ atan2_allHeadsHaveMeaning_complex
    exact ⟨E, phaseCutEnv, 0, hE, phase_cut_source E⟩
  · intro E _ env t ⟨_, ht⟩
    exact ⟨rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingInLaurentForm, List.mem_singleton_self _,
      ⟨by simp [rubi04_01_05Rule007PowerOfLinearInCosAndSinRewritingInLaurentForm], ht⟩⟩

end OSR.Rubi
