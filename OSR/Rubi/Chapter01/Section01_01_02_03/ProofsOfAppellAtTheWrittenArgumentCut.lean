module

public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRule058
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

/-- Exact source selectors, without an added Appell-domain guard. -/
def rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors : CalculusRule :=
  {rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedForm with
    id := "integration.rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors"
    offCutReal := []
    offCutComplex := []
    excluded := []
    conditions := rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedForm.conditions.take 3 }

noncomputable def rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads : List HeadSemantics := rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedForm.heads

/-- A regular source point maps to the cut of a nonterminating head. -/
theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "b" then -2 else if s = "p" then -1 else if s = "q" then -1 else 1
  have hhead := hE Heads.appellF1 (by simp [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedForm.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.appellF1] at hhead
  have hbad : ¬ E.headDefined ⟨"rubi1", "AppellF1"⟩ [1 / 2, 1, 1, 3 / 2, 2, -1] := by
    intro hv
    have hd := (hhead ([1 / 2, 1, 1, 3 / 2, 2, -1] : List ℝ)).2.1 hv
    exact hd.2.2.1.elim (fun hlt => (show ¬ (2 : ℝ) < 1 by norm_num) hlt) one_not_nonpositive
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedForm, env, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff]
  · have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < x := Ioi_mem_nhds one_pos
    have hp : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x ^ 2 :=
      (show ContinuousAt (fun x : ℝ => 1 + x ^ 2) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hn : ∀ᶠ x : ℝ in 𝓝 1, 1 + -2 * x ^ 2 ≠ 0 :=
      (show ContinuousAt (fun x : ℝ => 1 + -2 * x ^ 2) 1 by fun_prop).eventually_mem (isOpen_compl_singleton.mem_nhds (by norm_num))
    filter_upwards [hx, hp, hn] with x hx hp hn
    have hd := source_negative_power_defined _ hn
    have hi : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩
    real_defined [r, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedForm, env, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, hx, hp, hn, hd, hi, zpow_ofNat]
    exact Or.inr (by simpa only [neg_mul, one_mul] using hn)
  · real_defined [r, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedForm, env, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, hbad, DefinedArgumentsWithPowers, evalArgumentsWithPowers]

/-- Avoid the auxiliary head by splitting the binomial with the cut argument. -/
def rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors with shape := .antiderivRec} (.left .factor (.pow (binomial "c" "d" (.pow (.var "x") (.int 2))) (.var "q"))) "a" "b" (.pow (.var "x") (.int 2)) (.var "p")

def rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- This one-step reduction adds no restriction to the written selectors. -/
theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The same algebraic reduction avoids both argument cuts over ℂ. -/
theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The order split covers the written source even where the displayed head has no value. -/
theorem rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads [rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.real rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads from appellF1_allHeadsHaveMeaning_real)
  let r := rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "b" then -2 else if s = "p" then -1 else if s = "q" then -1 else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedForm, env, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff]
  · simp only [CoverageReading.real]
    have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < x := Ioi_mem_nhds one_pos
    have hp : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x ^ 2 :=
      (show ContinuousAt (fun x : ℝ => 1 + x ^ 2) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hn : ∀ᶠ x : ℝ in 𝓝 1, 1 + -2 * x ^ 2 ≠ 0 :=
      (show ContinuousAt (fun x : ℝ => 1 + -2 * x ^ 2) 1 by fun_prop).eventually_mem (isOpen_compl_singleton.mem_nhds (by norm_num))
    filter_upwards [hx, hp, hn] with x hx hp hn
    have hd := source_negative_power_defined _ hn
    have hi : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩
    real_defined [r, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_03Rule058TwoQuadraticBinomialPowersClosedForm, env, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, hx, hp, hn, hd, hi, zpow_ofNat]
    exact Or.inr (by simpa only [neg_mul, one_mul] using hn)
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi
