module

public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsOfQuarticLeadingTermsAtZero
public import OSR.Toolkit.VariantCoverage

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.BinomialOrderSplitting Filter Topology

/-! Splitting the quadratic binomial lowers its order by an integer. The resulting
residuals require neither the weighted-degree divisor nor a power of the coordinate
with nonclosed exponent. The same proof covers the whole written source, including zero
when the source itself has a value there. -/

private def splitSample {𝕜 : Type} [Field 𝕜] (resonant : Bool) (k : String) : 𝕜 :=
  if k = "a" then 2 else if resonant && k == "q" then 2 else if resonant && k == "p" then -5 / 4 else 1

private theorem quartic_real_charts : ∀ᶠ v : ℝ in 𝓝 1,
    0 < 1 + v ^ 2 ∧ 0 < 2 + v ^ 2 + v ^ 4 ∧ 0 < 2 + v ^ 4 :=
  Eventually.of_forall fun _ => ⟨by positivity, by positivity, by positivity⟩

private theorem quartic_complex_charts : ∀ᶠ v : ℂ in 𝓝 1,
    1 + v ^ 2 ∈ Complex.slitPlane ∧ 2 + v ^ 2 + v ^ 4 ∈ Complex.slitPlane ∧
      2 + v ^ 4 ∈ Complex.slitPlane := by
  have h₁ := ((show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 1 by fun_prop).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])))
  have h₂ := ((show ContinuousAt (fun v : ℂ => 2 + v ^ 2 + v ^ 4) 1 by fun_prop).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])))
  have h₃ := ((show ContinuousAt (fun v : ℂ => 2 + v ^ 4) 1 by fun_prop).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])))
  exact h₁.and (h₂.and h₃)

/-- Written coefficient and order tests, without nonzero-pattern approximations. -/
def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten : CalculusRule :=
  {rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted with
    id := rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.id ++ "AsWritten"
    legacyId := rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.legacyId
    conditions := rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.conditions.take 4}

def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten.heads : List HeadSemantics := []

/-- At `a = 2`, all other scalars one, the source is regular at zero,
but the residual raises zero to an exponent that is not syntactically closed. -/
theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten.heads .real := by
  let r := rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten
  let env : String → ℝ := fun k => if k = "a" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_ r.integrals[0] (List.getElem_mem ..) ?_ hnone
  · real_defined [r, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have hU : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) 0 by fun_prop).eventually_mem
        (isOpen_Ioi.mem_nhds (by norm_num))
    have hQ : ∀ᶠ v : ℝ in 𝓝 0, 0 < 2 + v ^ 2 + v ^ 4 :=
      (show ContinuousAt (fun v : ℝ => 2 + v ^ 2 + v ^ 4) 0 by fun_prop).eventually_mem
        (isOpen_Ioi.mem_nhds (by norm_num))
    filter_upwards [hU, hQ] with v hU hQ
    real_defined [r, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hU, hQ, hU.ne', hQ.ne']
  · real_defined [r, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2`, all other scalars one, the source is regular at zero,
but the residual raises zero to an exponent that is not syntactically closed. -/
theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten.heads .complex := by
  let r := rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten
  let env : String → ℂ := fun k => if k = "a" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_ r.integrals[0] (List.getElem_mem ..) ?_ hnone.2.2
  · complex_defined [r, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · have hU : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 0 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hQ : ∀ᶠ v : ℂ in 𝓝 0, 2 + v ^ 2 + v ^ 4 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + v ^ 2 + v ^ 4) 0 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hU, hQ] with v hU hQ
    complex_defined [r, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hU, hQ, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hQ]
  · complex_defined [r, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- Split the binomial without a total-degree divisor or a source-point exclusion. -/
def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWrittenByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten
    (.left .factor (.pow (.app2 .add (binomial "a" "b" (.pow (.var "x") (.int 2))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) "d" "e" (.pow (.var "x") (.int 2)) (.var "q")

def rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWrittenByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The split covers the full written real source domain. -/
theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWrittenByBinomialOrderSplitting_holds_real :
    rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWrittenByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWrittenByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The split covers the full written complex source domain. -/
theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWrittenByBinomialOrderSplitting_holds_complex :
    rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWrittenByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWrittenByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)



/-- The split residuals apply to the entire written real source. -/
theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten [] [rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWrittenByBinomialOrderSplitting] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, splitSample false, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · real_defined [CoverageReading.real, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, splitSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
    · filter_upwards [quartic_real_charts] with x hx
      obtain ⟨hU, hV, hW⟩ := hx
      real_defined [CoverageReading.real, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, splitSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hU, hV, hW, hU.ne', hV.ne', hW.ne']
  · intro E _ env t h
    exact ⟨rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWrittenByBinomialOrderSplitting, by simp, h.1, h.2⟩

/-- The split residuals apply to the entire written complex source. -/
theorem rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten [] [rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWrittenByBinomialOrderSplitting] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, splitSample false, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · complex_defined [CoverageReading.complex, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, splitSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    · filter_upwards [quartic_complex_charts] with x hx
      obtain ⟨hU, hV, hW⟩ := hx
      complex_defined [CoverageReading.complex, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWritten, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, splitSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hU, hV, hW, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hV, Complex.slitPlane_ne_zero hW]
  · intro E _ env t h
    exact ⟨rubi01_02_02_03Rule011QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsWrittenByBinomialOrderSplitting, by simp, h.1, h.2⟩

/-- Written coefficient and order tests, without nonzero-pattern approximations. -/
def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten : CalculusRule :=
  {rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted with
    id := rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.id ++ "AsWritten"
    legacyId := rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.legacyId
    conditions := rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.conditions.take 3}

def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten.heads : List HeadSemantics := []

/-- At `a = 2`, all other scalars one, the source is regular at zero,
but the residual raises zero to an exponent that is not syntactically closed. -/
theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten.heads .real := by
  let r := rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten
  let env : String → ℝ := fun k => if k = "a" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_ r.integrals[0] (List.getElem_mem ..) ?_ hnone
  · real_defined [r, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have hU : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) 0 by fun_prop).eventually_mem
        (isOpen_Ioi.mem_nhds (by norm_num))
    have hQ : ∀ᶠ v : ℝ in 𝓝 0, 0 < 2 + v ^ 4 :=
      (show ContinuousAt (fun v : ℝ => 2 + v ^ 4) 0 by fun_prop).eventually_mem
        (isOpen_Ioi.mem_nhds (by norm_num))
    filter_upwards [hU, hQ] with v hU hQ
    real_defined [r, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hU, hQ, hU.ne', hQ.ne']
  · real_defined [r, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2`, all other scalars one, the source is regular at zero,
but the residual raises zero to an exponent that is not syntactically closed. -/
theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten.heads .complex := by
  let r := rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten
  let env : String → ℂ := fun k => if k = "a" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_ r.integrals[0] (List.getElem_mem ..) ?_ hnone.2.2
  · complex_defined [r, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · have hU : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 0 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hQ : ∀ᶠ v : ℂ in 𝓝 0, 2 + v ^ 4 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + v ^ 4) 0 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hU, hQ] with v hU hQ
    complex_defined [r, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hU, hQ, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hQ]
  · complex_defined [r, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- Split the binomial without a total-degree divisor or a source-point exclusion. -/
def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWrittenByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten
    (.left .factor (.pow (binomial "a" "c" (.pow (.var "x") (.int 4))) (.var "p"))) "d" "e" (.pow (.var "x") (.int 2)) (.var "q")

def rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWrittenByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The split covers the full written real source domain. -/
theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWrittenByBinomialOrderSplitting_holds_real :
    rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWrittenByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWrittenByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The split covers the full written complex source domain. -/
theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWrittenByBinomialOrderSplitting_holds_complex :
    rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWrittenByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWrittenByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)


/-- The split residuals apply to the entire written real source. -/
theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten [] [rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWrittenByBinomialOrderSplitting] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, splitSample false, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · real_defined [CoverageReading.real, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, splitSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
    · filter_upwards [quartic_real_charts] with x hx
      obtain ⟨hU, hV, hW⟩ := hx
      real_defined [CoverageReading.real, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, splitSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hU, hV, hW, hU.ne', hV.ne', hW.ne']
  · intro E _ env t h
    exact ⟨rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWrittenByBinomialOrderSplitting, by simp, h.1, h.2⟩

/-- The split residuals apply to the entire written complex source. -/
theorem rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten [] [rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWrittenByBinomialOrderSplitting] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, splitSample false, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · complex_defined [CoverageReading.complex, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, splitSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    · filter_upwards [quartic_complex_charts] with x hx
      obtain ⟨hU, hV, hW⟩ := hx
      complex_defined [CoverageReading.complex, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWritten, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, splitSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hU, hV, hW, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hV, Complex.slitPlane_ne_zero hW]
  · intro E _ env t h
    exact ⟨rubi01_02_02_03Rule012QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsWrittenByBinomialOrderSplitting, by simp, h.1, h.2⟩

end OSR.Rubi
