module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.ProofsDoubleExponentialGaussOnFullComplexSource
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # The written exponential Gauss primitive at zero exterior rate -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def zeroRateSample (p : ℂ) (s : String) : ℂ :=
  if s = "p" then p else if s = "F" then 2 else if s = "c" then 0 else 1

private theorem half_not_intCast (k : ℤ) : (1 / 2 : ℂ) ≠ k := by
  intro h
  have h' : (2 : ℂ) * (k : ℂ) = 1 := by rw [← h]; norm_num
  have hk : (2 : ℤ) * k = 1 := by exact_mod_cast h'
  omega

private theorem eventually_one_add_cpow_two_slit :
    ∀ᶠ v : ℂ in 𝓝 0, 1 + (2 : ℂ) ^ v ∈ Complex.slitPlane := by
  have hc : Continuous (fun v : ℂ => 1 + Complex.exp (Complex.log 2 * v)) := by fun_prop
  have hslit : (1 + Complex.exp (Complex.log 2 * 0) : ℂ) ∈ Complex.slitPlane := by
    norm_num [Complex.mem_slitPlane_iff]
  simpa only [Complex.cpow_def_of_ne_zero (show (2 : ℂ) ≠ 0 by norm_num), Complex.mem_slitPlane_iff] using
    hc.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hslit)

local macro "zero_rate" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, zeroRateSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, Function.update, intValue?_eq_some_iff, Complex.cpow_neg_one,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.args])

/-- The release order selector does not restrict the exterior exponential rate. -/
def rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted : CalculusRule :=
  { rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm with
    id := "integration.rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted"
    conditions := [.int (.var "p"), .gt (.int 0) (.var "p")]
    offCutComplex := [] }

def rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.heads : List HeadSemantics := rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm.heads

/-- At `G=H=1` the written prefactor has zero divisor on a regular source interval. -/
theorem rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted_not_holds_complex :
    ¬ rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  change rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.HoldsOnDomain _ _ _ _ rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.body at hr
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted) rfl (zeroRateSample (-1)) 0 ?_ ?_ ?_ hr
  · intro c hc
    simp only [rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hi : ∃ k : ℤ, (-1 : ℂ) = ↑k := ⟨-1, by norm_num⟩
    rcases hc with rfl | rfl <;> zero_rate [hi]
  · filter_upwards [eventually_one_add_cpow_two_slit] with w hw
    zero_rate [rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted, rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm, Complex.mem_slitPlane_iff, hw]
    exact Or.inl (by simpa [Complex.mem_slitPlane_iff] using hw)
  · zero_rate [rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted, rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm]

/-- The release order selector does not restrict the exterior exponential rate. -/
def rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted : CalculusRule :=
  { rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm with
    id := "integration.rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted"
    conditions := [.nint (.var "p")]
    offCutComplex := [] }

def rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.heads : List HeadSemantics := rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm.heads

/-- At `G=H=1` the written prefactor has zero divisor on a regular source interval. -/
theorem rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted_not_holds_complex :
    ¬ rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  change rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.HoldsOnDomain _ _ _ _ rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.body at hr
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted) rfl (zeroRateSample (1 / 2)) 0 ?_ ?_ ?_ hr
  · intro c hc
    simp only [rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted, List.mem_singleton] at hc
    subst c
    zero_rate [half_not_intCast]
  · filter_upwards [eventually_one_add_cpow_two_slit] with w hw
    zero_rate [rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted, rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm, Complex.mem_slitPlane_iff, hw]
    exact Or.inl (by simpa [Complex.mem_slitPlane_iff] using hw)
  · zero_rate [rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted, rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm]

private def doubleGaussSample (p : ℂ) (s : String) : ℂ := if s = "p" then p else 1

private theorem double_gauss_sample_body (E : HeadInterpretation ℂ) (p : ℂ) :
    ∀ w : ℂ, (CoverageReading.complex E).defined doubleGaussSource
      (Function.update (doubleGaussSample p) "x" w) doubleGaussSource.body := by
  intro w
  simp [CoverageReading.complex, doubleGaussSample, doubleGaussSource,
    rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, HasValueOffCuts, PrincipalDomain.complex, Expr.variesWith,
    Expr.varList, Expr.closed, Function.update, evalWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff]

private theorem double_gauss_covers (r parent : CalculusRule) (hb : r.body = doubleGaussSource.body)
    (hx : r.x = "x") (hv : r.varyingVariables = ["x"])
    (hp : parent.body = r.body) (hpe : parent.excluded = []) (hpv : parent.residualIntegralHoles = []) :
    ∀ E : HeadInterpretation ℂ, (CoverageReading.complex E).CoversAt r
      [doubleGaussStationary parent,
       doubleGaussPhase parent firstExpOffset firstExpRate doubleFirstResidual "OnFirstLogPhase",
       doubleGaussPhase parent outerExpOffset outerExpRate doubleOuterResidual "OnExteriorLogPhase"] := by
  intro E env x h
  let z := doubleGaussStationary parent
  let a := doubleGaussPhase parent firstExpOffset firstExpRate doubleFirstResidual "OnFirstLogPhase"
  let b := doubleGaussPhase parent outerExpOffset outerExpRate doubleOuterResidual "OnExteriorLogPhase"
  have hDom : ∀ᶠ y in 𝓝 x, (CoverageReading.complex E).defined r (Function.update env "x" y) r.body := by
    simpa only [hx] using h.2
  have hAt : (env "G" ≠ 0 ∧ env "H" ≠ 0) ∧ env "F" ≠ 0 := by
    have hh := hDom.self_of_nhds
    simp [CoverageReading.complex, hb, hv, doubleGaussSource, rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm,
      HasValueOffCuts, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed, Function.update,
      evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hh
    exact ⟨hh.1, hh.2.1⟩
  have hza : z.varyingVariables = ["x"] := by
    change "x" :: parent.residualIntegralHoles = ["x"]
    rw [hpv]
  have haDom : ∀ᶠ y in 𝓝 x, (CoverageReading.complex E).defined a (Function.update env "x" y) r.body := by
    filter_upwards [hDom] with y hy
    simp only [CoverageReading.complex, hv] at hy
    change HasValueOffCuts _ _ .complex ["x", "I1"] _ _
    simpa [hb, doubleGaussSource, rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm,
      HasValueOffCuts, Expr.variesWith, Expr.varList] using hy
  let d := env "d" * env "e" * Complex.log (env "F")
  let g := env "g" * env "h" * Complex.log (env "G") + env "s" * env "t" * Complex.log (env "H")
  by_cases hd : d = 0
  · by_cases hg : g = 0
    · refine ⟨z, List.mem_cons_self .., ?_, ?_⟩
      · intro c hc
        change c ∈ [.eq firstExpRate (.int 0), .eq outerExpRate (.int 0)] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
            evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hAt.2, d] using And.intro hAt.2 hd
        · simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
            evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hAt.1.1, hAt.1.2, g] using And.intro hAt.1 hg
      · change ∀ᶠ y in 𝓝 x, (CoverageReading.complex E).defined z (Function.update env "x" y)
          (undefinedAtZerosOf parent.body parent.excluded)
        simpa [hp, hpe, undefinedAtZerosOf, CoverageReading.complex, hza, hv] using hDom
    · refine ⟨b, by simp [b], ?_, ?_⟩
      · intro c hc
        obtain rfl := List.mem_singleton.1 hc
        simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
          evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hAt.1.1, hAt.1.2, g] using And.intro hAt.1 hg
      · change ∀ᶠ y in 𝓝 x, (CoverageReading.complex E).defined a (Function.update env "x" y)
          (undefinedAtZerosOf parent.body parent.excluded)
        simpa [hp, hpe, undefinedAtZerosOf] using haDom
  · refine ⟨a, by simp [a], ?_, ?_⟩
    · intro c hc
      obtain rfl := List.mem_singleton.1 hc
      simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hAt.2, d] using And.intro hAt.2 hd
    · simpa [a, doubleGaussPhase, expBinomialOnLogPhase, hp, hpe, undefinedAtZerosOf,
        undefinedOnBranchCutsOf, CoverageReading.complex] using haDom

/-- The stationary primitive and two affine phase charts cover the written source. -/
theorem rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted_covered_by_variants_complex :
    rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.CoveredByVariants rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.heads
      [rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAtStationaryValue,
       rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormOnFirstLogPhase,
       rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormOnExteriorLogPhase] .complex := by
  refine ⟨by simp, by decide, ?_, fun E _ => double_gauss_covers rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm rfl rfl rfl rfl rfl rfl E⟩
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex
    rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.heads hypergeometric2F1_allHeadsHaveMeaning_complex
  refine ⟨E, doubleGaussSample (-1), 0, hE, ?_, ?_⟩
  · intro c hc
    simp only [rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨trivial, -1, by norm_num [CoverageReading.complex, doubleGaussSample, evalWithPowers]⟩
    · norm_num [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        doubleGaussSample, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  · exact Eventually.of_forall (double_gauss_sample_body E (-1))

/-- The stationary primitive and two affine phase charts cover the written source. -/
theorem rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted_covered_by_variants_complex :
    rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.CoveredByVariants rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.heads
      [rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAtStationaryValue,
       rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormOnFirstLogPhase,
       rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormOnExteriorLogPhase] .complex := by
  refine ⟨by simp, by decide, ?_, fun E _ => double_gauss_covers rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm rfl rfl rfl rfl rfl rfl E⟩
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex
    rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted.heads hypergeometric2F1_allHeadsHaveMeaning_complex
  refine ⟨E, doubleGaussSample (1 / 2), 0, hE, ?_, ?_⟩
  · intro c hc
    simp only [rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain rfl := hc
    refine ⟨trivial, ?_⟩
    rintro ⟨k, hk⟩
    have hk : (1 / 2 : ℂ) = k := (intValue?_eq_some_iff _ _).1 hk
    have hk' : (2 : ℂ) * (k : ℂ) = 1 := by rw [← hk]; norm_num
    have hi : (2 : ℤ) * k = 1 := by exact_mod_cast hk'
    omega
  · exact Eventually.of_forall (double_gauss_sample_body E (1 / 2))

end OSR.Rubi
