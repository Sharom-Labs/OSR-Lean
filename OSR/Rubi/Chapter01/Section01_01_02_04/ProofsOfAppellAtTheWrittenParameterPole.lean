module

public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRule066
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.Toolkit.AppellF1Calc

@[expose] public section
noncomputable section

/-!
# The written AppellF1 at its parameter pole

The source has a regular neighborhood of `x = 1`. At this point the
printed head's lower parameter is `0`, while the prefactor is defined.
The replacement expands one binomial power without evaluating the head.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample
open OSR.Toolkit OSR.Toolkit.BinomialOrderSplitting Filter Topology

/-- The release formula with its selectors, before any auxiliary-domain guard. -/
def rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors : CalculusRule :=
  {rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm with
    id := "integration.rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors"
    offCutReal := []
    offCutComplex := []
    excluded := []
    conditions := rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm.conditions.take 5 }

noncomputable def rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads : List HeadSemantics := rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm.heads

/-- At the regular source point, the registered head cannot have a value. -/
theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then -3 else if s = "p" then -1 else if s = "q" then -1 else if s = "d" then 2 else 1
  have hhead := (hE Heads.appellF1 (by simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm.heads]) _ rfl)
  simp only [HeadInterpretation.GivesMeaning, Heads.appellF1] at hhead
  have hbad : ¬ E.headDefined ⟨"rubi1", "AppellF1"⟩ [-1, 1, 1, 0, -1, -2] := by
    intro hv
    have hd := (hhead ([-1, 1, 1, 0, -1, -2] : List ℝ)).2.1 hv
    exact hd.2.1 ⟨1, by norm_num⟩
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff]
  · have hX : ContinuousAt (fun x : ℝ => x ^ 2) 1 := by fun_prop
    have h0 : ∀ᶠ x : ℝ in 𝓝 1, 0 < x :=
      (continuousAt_id).eventually_mem (Ioi_mem_nhds (by norm_num))
    have h1 : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x ^ 2 :=
      (continuousAt_const.add hX).eventually_mem (Ioi_mem_nhds (by norm_num))
    have h2 : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + 2 * x ^ 2 :=
      (continuousAt_const.add (continuousAt_const.mul hX)).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [h0, h1, h2] with x h0 h1 h2
    real_defined [r, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, Function.update, h0, h1, h2]
  · real_defined [r, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, Function.update, hbad, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
      Complex.one_cpow, Complex.cpow_one, Complex.inv_re, Complex.inv_im]

/-- At the regular source point, the registered head cannot have a value. -/
theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors_not_holds_complex :
    ¬ rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then -3 else if s = "p" then -1 else if s = "q" then -1 else if s = "d" then 2 else 1
  have hhead := (hE Heads.appellF1 (by simp [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm.heads]) _ rfl)
  simp only [HeadInterpretation.GivesMeaning, Heads.appellF1] at hhead
  have hbad : ¬ E.headDefined ⟨"rubi1", "AppellF1"⟩ [-1, 1, 1, 0, -1, -2] := by
    intro hv
    have hd := (hhead ([-1, 1, 1, 0, -1, -2] : List ℂ)).2.1 hv
    exact hd.2.1 ⟨1, by norm_num⟩
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE).2.2
  · complex_defined [r, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff]
  · have hX : ContinuousAt (fun x : ℂ => x ^ 2) 1 := by fun_prop
    have h0 : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
      (continuousAt_id).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have h1 : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ^ 2 ∈ Complex.slitPlane :=
      (continuousAt_const.add hX).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have h2 : ∀ᶠ x : ℂ in 𝓝 1, 1 + 2 * x ^ 2 ∈ Complex.slitPlane :=
      (continuousAt_const.add (continuousAt_const.mul hX)).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [h0, h1, h2] with x h0 h1 h2
    complex_defined [r, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, Function.update, h0, h1, h2]
  · complex_defined [r, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, Function.update, hbad, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
      Complex.one_cpow, Complex.cpow_one, Complex.inv_re, Complex.inv_im]

/-- The order split works on the whole written source chart, including the pole. -/
def rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors with shape := .antiderivRec}
    (.left (.right (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) .factor) (.pow (binomial "c" "d" (.pow (.var "x") (.int 2))) (.var "q"))) "a" "b" (.pow (.var "x") (.int 2)) (.var "p")

def rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The order split covers the written source even where the displayed head has no value. -/
theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.real rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads from appellF1_allHeadsHaveMeaning_real)
  let r := rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then -3 else if s = "p" then -1 else if s = "q" then -1 else if s = "d" then 2 else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff]
  · simp only [CoverageReading.real]
    have hX : ContinuousAt (fun x : ℝ => x ^ 2) 1 := by fun_prop
    have h0 : ∀ᶠ x : ℝ in 𝓝 1, 0 < x :=
      (continuousAt_id).eventually_mem (Ioi_mem_nhds (by norm_num))
    have h1 : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x ^ 2 :=
      (continuousAt_const.add hX).eventually_mem (Ioi_mem_nhds (by norm_num))
    have h2 : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + 2 * x ^ 2 :=
      (continuousAt_const.add (continuousAt_const.mul hX)).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [h0, h1, h2] with x h0 h1 h2
    real_defined [r, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, Function.update, h0, h1, h2]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The order split covers the written source even where the displayed head has no value. -/
theorem rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads [rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads from appellF1_allHeadsHaveMeaning_complex)
  let r := rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then -3 else if s = "p" then -1 else if s = "q" then -1 else if s = "d" then 2 else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.complex]
    complex_defined [r, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff]
  · simp only [CoverageReading.complex]
    have hX : ContinuousAt (fun x : ℂ => x ^ 2) 1 := by fun_prop
    have h0 : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
      (continuousAt_id).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have h1 : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ^ 2 ∈ Complex.slitPlane :=
      (continuousAt_const.add hX).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have h2 : ∀ᶠ x : ℂ in 𝓝 1, 1 + 2 * x ^ 2 ∈ Complex.slitPlane :=
      (continuousAt_const.add (continuousAt_const.mul hX)).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [h0, h1, h2] with x h0 h1 h2
    complex_defined [r, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_04Rule066XPowerTimesTwoQuadraticBinomialPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, Function.update, h0, h1, h2]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi
