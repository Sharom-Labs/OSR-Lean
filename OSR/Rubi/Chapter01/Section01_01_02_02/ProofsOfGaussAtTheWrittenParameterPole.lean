module

public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRule039
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.Toolkit.Hypergeometric2F1Calc

@[expose] public section
noncomputable section

/-!
# The written Hypergeometric2F1 at its parameter pole

The source has a regular neighborhood of `x = 1`. At this point the
printed head's lower parameter is `0`, while the prefactor is defined.
The replacement expands one binomial power without evaluating the head.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample
open OSR.Toolkit OSR.Toolkit.BinomialOrderSplitting Filter Topology

/-- The release formula with its selectors, before any auxiliary-domain guard. -/
def rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors : CalculusRule :=
  {rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm with
    id := "integration.rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors"
    offCutReal := []
    offCutComplex := []
    excluded := []
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))), (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 1)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))])))
    conditions := [.or (.nint (.var "p")) (.ge (.int 0) (.var "p")),
      .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
      .or (.gt (.int 0) (.var "p")) (.gt (.var "a") (.int 0)),
      .ne (.var "c") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0)] }

noncomputable def rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors.heads : List HeadSemantics := rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm.heads

/-- At the regular source point, the registered head cannot have a value. -/
theorem rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then -3 else if s = "p" then -1 else 1
  have hhead := (hE Heads.hypergeometric2F1 (by simp [rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors.heads, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm.heads]) _ rfl)
  simp only [HeadInterpretation.GivesMeaning, Heads.hypergeometric2F1] at hhead
  have hbad : ¬ E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [1, -1, 0, -1] := by
    intro hv
    have hd := (hhead ([1, -1, 0, -1] : List ℝ)).2.1 hv
    rcases hd with ⟨_, h, _⟩ | ⟨h, _, _⟩
    · exact h ⟨1, by norm_num⟩
    · norm_num at h
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff]
  · have hX : ContinuousAt (fun x : ℝ => x ^ 2) 1 := by fun_prop
    have h0 : ∀ᶠ x : ℝ in 𝓝 1, 0 < x :=
      (continuousAt_id).eventually_mem (Ioi_mem_nhds (by norm_num))
    have h1 : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x ^ 2 :=
      (continuousAt_const.add hX).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [h0, h1] with x h0 h1
    real_defined [r, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, Function.update, h0, h1]
  · real_defined [r, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, Function.update, hbad, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
      Complex.one_cpow, Complex.cpow_one, Complex.inv_re, Complex.inv_im]

/-- At the regular source point, the registered head cannot have a value. -/
theorem rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors_not_holds_complex :
    ¬ rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then -3 else if s = "p" then -1 else 1
  have hhead := (hE Heads.hypergeometric2F1 (by simp [rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors.heads, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm.heads]) _ rfl)
  simp only [HeadInterpretation.GivesMeaning, Heads.hypergeometric2F1] at hhead
  have hbad : ¬ E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [1, -1, 0, -1] := by
    intro hv
    have hd := (hhead ([1, -1, 0, -1] : List ℂ)).2.1 hv
    rcases hd with ⟨_, h, _⟩ | ⟨h, _, _⟩
    · exact h ⟨1, by norm_num⟩
    · norm_num at h
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE).2.2
  · complex_defined [r, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff]
  · have hX : ContinuousAt (fun x : ℂ => x ^ 2) 1 := by fun_prop
    have h0 : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
      (continuousAt_id).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have h1 : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ^ 2 ∈ Complex.slitPlane :=
      (continuousAt_const.add hX).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [h0, h1] with x h0 h1
    complex_defined [r, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, Function.update, h0, h1]
  · complex_defined [r, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, Function.update, hbad, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
      Complex.one_cpow, Complex.cpow_one, Complex.inv_re, Complex.inv_im]

/-- The order split works on the whole written source chart, including the pole. -/
def rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors with shape := .antiderivRec}
    (.right (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) .factor) "a" "b" (.pow (.var "x") (.int 2)) (.var "p")

def rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The order split covers the written source even where the displayed head has no value. -/
theorem rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors.heads [rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.real rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors.heads from hypergeometric2F1_allHeadsHaveMeaning_real)
  let r := rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then -3 else if s = "p" then -1 else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff]
  · simp only [CoverageReading.real]
    have hX : ContinuousAt (fun x : ℝ => x ^ 2) 1 := by fun_prop
    have h0 : ∀ᶠ x : ℝ in 𝓝 1, 0 < x :=
      (continuousAt_id).eventually_mem (Ioi_mem_nhds (by norm_num))
    have h1 : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x ^ 2 :=
      (continuousAt_const.add hX).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [h0, h1] with x h0 h1
    real_defined [r, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, Function.update, h0, h1]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The order split covers the written source even where the displayed head has no value. -/
theorem rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors.heads [rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors.heads from hypergeometric2F1_allHeadsHaveMeaning_complex)
  let r := rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then -3 else if s = "p" then -1 else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.complex]
    complex_defined [r, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff]
  · simp only [CoverageReading.complex]
    have hX : ContinuousAt (fun x : ℂ => x ^ 2) 1 := by fun_prop
    have h0 : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
      (continuousAt_id).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have h1 : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ^ 2 ∈ Complex.slitPlane :=
      (continuousAt_const.add hX).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [h0, h1] with x h0 h1
    complex_defined [r, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedFormOnWrittenSelectors, rubi01_01_02_02Rule039XPowerTimesQuadraticBinomialPowerClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, Function.update, h0, h1]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi
