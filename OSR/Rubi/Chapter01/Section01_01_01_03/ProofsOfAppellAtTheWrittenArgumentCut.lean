module

public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules073To078AndVersion4_16Rules061To066
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.Toolkit.AppellF1Calc

@[expose] public section
noncomputable section

/-!
# The written Appell formula on the registered cut

A negative integral exponent allows its source base to be negative
and nonzero near one. Its defining power stays regular there.
The corresponding nonterminating Appell
argument is greater than one throughout that neighborhood.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample
open OSR.Toolkit OSR.Toolkit.BinomialOrderSplitting Filter Topology

/-- The upper parameter in the witness does not make the head a polynomial. -/
private theorem one_not_nonpositive : ¬ IsNonpositiveInteger (1 : ℝ) := by
  rintro ⟨k, hk⟩
  have hp : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- A negative integral order does not require its real base to be positive. -/
private theorem source_negative_power_defined (a : ℝ) (ha : a ≠ 0) :
    PowerExtension.real.powDefined a (-1) := by
  rw [real_powDefined_iff]
  exact Or.inr ⟨ha, -1, by norm_num⟩

private theorem half_not_int (k : ℤ) : (1 / 2 : ℝ) ≠ k := by
  intro h
  have he : (2 : ℝ) * k = 1 := by linarith
  have hi : (2 : ℤ) * k = 1 := by exact_mod_cast he
  omega

/-- Exact source selectors, without an added Appell-domain guard. -/
def rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors : CalculusRule :=
  {rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm with
    id := "integration.rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors"
    offCutReal := []
    offCutComplex := []
    excluded := []
    conditions := [.nint (.var "m"),
      .nint (.var "n"),
      .gt (.var "c") (.int 0),
      .or (.int (.var "p")) (.gt (.var "e") (.int 0)),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)]
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "n")) (.pow (.var "e") (.var "p"))) (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "x")) (.pow (.var "e") (.int (-1))))]))) }

noncomputable def rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors.heads : List HeadSemantics := rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm.heads

/-- A regular source point maps to the cut of a nonterminating head. -/
theorem rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "n" then 1 / 2 else if s = "f" then -2 else if s = "p" then -1 else 1
  have hhead := hE Heads.appellF1 (by simp [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors.heads, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.appellF1] at hhead
  have hbad : ¬ E.headDefined ⟨"rubi1", "AppellF1"⟩ [3 / 2, -(1 / 2), 1, 5 / 2, -1, 2] := by
    intro hv
    have hd := (hhead ([3 / 2, -(1 / 2), 1, 5 / 2, -1, 2] : List ℝ)).2.1 hv
    exact hd.2.2.2.elim (fun hlt => (show ¬ (2 : ℝ) < 1 by norm_num) hlt) one_not_nonpositive
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm, env, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, half_not_int, not_exists]
  · have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < x := Ioi_mem_nhds one_pos
    have hp : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hn : ∀ᶠ x : ℝ in 𝓝 1, 1 + -2 * x ≠ 0 :=
      (show ContinuousAt (fun x : ℝ => 1 + -2 * x) 1 by fun_prop).eventually_mem (isOpen_compl_singleton.mem_nhds (by norm_num))
    filter_upwards [hx, hp, hn] with x hx hp hn
    have hd := source_negative_power_defined _ hn
    have hi : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩
    real_defined [r, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm, env, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, hx, hp, hn, hd, hi, zpow_ofNat]
    exact Or.inr (by simpa only [neg_mul, one_mul] using hn)
  · real_defined [r, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm, env, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, hbad, DefinedArgumentsWithPowers, evalArgumentsWithPowers]

/-- Avoid the auxiliary head by splitting the binomial with the cut argument. -/
def rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors with shape := .antiderivRec} (.right (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (binomial "c" "d" (.var "x")) (.var "n"))) .factor) "e" "f" (.var "x") (.var "p")

def rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- This one-step reduction adds no restriction to the written selectors. -/
theorem rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- Exact source selectors, without an added Appell-domain guard. -/
def rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedForm with
    id := "integration.rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors"
    offCutReal := []
    offCutComplex := []
    excluded := []
    conditions := [.nint (.var "m"),
      .nint (.var "n"),
      .gt (.var "c") (.int 0),
      .or (.int (.var "p")) (.gt (.var "e") (.int 0)),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)]
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "n")) (.pow (.var "e") (.var "p"))) (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "x")) (.pow (.var "e") (.int (-1))))]))) }

noncomputable def rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedForm.heads

/-- A regular source point maps to the cut of a nonterminating head. -/
theorem rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "n" then 1 / 2 else if s = "f" then -2 else if s = "p" then -1 else 1
  have hhead := hE Heads.appellF1 (by simp [rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors.heads, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedForm.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.appellF1] at hhead
  have hbad : ¬ E.headDefined ⟨"rubi1", "AppellF1"⟩ [3 / 2, -(1 / 2), 1, 5 / 2, -1, 2] := by
    intro hv
    have hd := (hhead ([3 / 2, -(1 / 2), 1, 5 / 2, -1, 2] : List ℝ)).2.1 hv
    exact hd.2.2.2.elim (fun hlt => (show ¬ (2 : ℝ) < 1 by norm_num) hlt) one_not_nonpositive
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedForm, env, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, half_not_int, not_exists]
  · have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < x := Ioi_mem_nhds one_pos
    have hp : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hn : ∀ᶠ x : ℝ in 𝓝 1, 1 + -2 * x ≠ 0 :=
      (show ContinuousAt (fun x : ℝ => 1 + -2 * x) 1 by fun_prop).eventually_mem (isOpen_compl_singleton.mem_nhds (by norm_num))
    filter_upwards [hx, hp, hn] with x hx hp hn
    have hd := source_negative_power_defined _ hn
    have hi : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩
    real_defined [r, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedForm, env, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, hx, hp, hn, hd, hi, zpow_ofNat]
    exact Or.inr (by simpa only [neg_mul, one_mul] using hn)
  · real_defined [r, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedForm, env, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, hbad, DefinedArgumentsWithPowers, evalArgumentsWithPowers]

/-- Avoid the auxiliary head by splitting the binomial with the cut argument. -/
def rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors with shape := .antiderivRec} (.right (.app2 .mul (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) (.pow (binomial "c" "d" (.var "x")) (.var "n"))) .factor) "e" "f" (.var "x") (.var "p")

def rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- This one-step reduction adds no restriction to the written selectors. -/
theorem rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The order split covers the written source even where the displayed head has no value. -/
theorem rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors.heads [rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.real rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors.heads from appellF1_allHeadsHaveMeaning_real)
  let r := rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "n" then 1 / 2 else if s = "f" then -2 else if s = "p" then -1 else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm, env, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, half_not_int, not_exists]
  · simp only [CoverageReading.real]
    have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < x := Ioi_mem_nhds one_pos
    have hp : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hn : ∀ᶠ x : ℝ in 𝓝 1, 1 + -2 * x ≠ 0 :=
      (show ContinuousAt (fun x : ℝ => 1 + -2 * x) 1 by fun_prop).eventually_mem (isOpen_compl_singleton.mem_nhds (by norm_num))
    filter_upwards [hx, hp, hn] with x hx hp hn
    have hd := source_negative_power_defined _ hn
    have hi : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩
    real_defined [r, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_03Rule073XPowerTimesTwoLinearPowersClosedForm, env, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, hx, hp, hn, hd, hi, zpow_ofNat]
    exact Or.inr (by simpa only [neg_mul, one_mul] using hn)
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The order split covers the written source even where the displayed head has no value. -/
theorem rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors.heads [rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.real rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors.heads from appellF1_allHeadsHaveMeaning_real)
  let r := rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "n" then 1 / 2 else if s = "f" then -2 else if s = "p" then -1 else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedForm, env, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, half_not_int, not_exists]
  · simp only [CoverageReading.real]
    have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < x := Ioi_mem_nhds one_pos
    have hp : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hn : ∀ᶠ x : ℝ in 𝓝 1, 1 + -2 * x ≠ 0 :=
      (show ContinuousAt (fun x : ℝ => 1 + -2 * x) 1 by fun_prop).eventually_mem (isOpen_compl_singleton.mem_nhds (by norm_num))
    filter_upwards [hx, hp, hn] with x hx hp hn
    have hd := source_negative_power_defined _ hn
    have hi : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩
    real_defined [r, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_03Version4_16Rule061XPowerTimesTwoLinearPowersClosedForm, env, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, hx, hp, hn, hd, hi, zpow_ofNat]
    exact Or.inr (by simpa only [neg_mul, one_mul] using hn)
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi
