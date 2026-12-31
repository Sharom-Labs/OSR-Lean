module

public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules044To049AndVersion4_16Rules030To031
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.Toolkit.Hypergeometric2F1Calc

@[expose] public section
noncomputable section

/-!
# The written Gauss argument beyond one

The written selectors can send a regular source point to the Gauss
cut. These counterexamples are about the registered single-branch
head, not evidence that a continuation on a chosen bank gives the
wrong derivative. The order split takes no hypergeometric value.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample
open OSR.Toolkit OSR.Toolkit.BinomialOrderSplitting Filter Topology

private theorem half_not_int (k : ℤ) : (1 / 2 : ℝ) ≠ k := by
  intro h
  have he : (2 : ℝ) * k = 1 := by linarith
  have hi : (2 : ℤ) * k = 1 := by exact_mod_cast he
  omega

private theorem neg_half_not_int (k : ℤ) : (-(1 / 2) : ℝ) ≠ k := by
  intro h
  exact half_not_int (-k) (by simpa using congrArg Neg.neg h)

private theorem complex_half_not_int (k : ℤ) : (1 / 2 : ℂ) ≠ k := by
  intro h
  exact half_not_int k (by simpa [Complex.div_re, Complex.normSq_apply] using congrArg Complex.re h)

private theorem complex_neg_half_not_int (k : ℤ) : (-(1 / 2) : ℂ) ≠ k := by
  intro h
  exact complex_half_not_int (-k) (by simpa using congrArg Neg.neg h)

private theorem neg_one_is_int (K : Type) [Field K] : ∃ k : ℤ, (-1 : K) = k :=
  ⟨-1, by norm_num⟩

private theorem one_not_nonpositive_real : ¬ IsNonpositiveInteger (1 : ℝ) := by
  rintro ⟨k, hk⟩
  have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

private theorem one_not_nonpositive_complex : ¬ IsNonpositiveInteger (1 : ℂ) := by
  rintro ⟨k, hk⟩
  exact one_not_nonpositive_real ⟨k, by simpa using congrArg Complex.re hk⟩

/-- The release formula without an auxiliary-domain guard. -/
def rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors : CalculusRule :=
  {rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm with
    id := "integration.rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors"
    offCutReal := []
    offCutComplex := []
    excluded := []
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.var "n")) (.pow (.app2 .mul (.var "b") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "n")), (.app2 .add (.var "m") (.int 1)), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1))))])))
    conditions := [.nint (.var "m"),
      .or (.int (.var "n")) (.gt (.var "c") (.int 0)),
      .or (.or (.or (.int (.var "n")) (.ne (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))))) (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0))) (.ge (.int 0) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1))))),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0)] }

noncomputable def rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads : List HeadSemantics := rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm.heads

/-- At `x = 1`, the source is defined but the nonterminating head is on the cut. -/
theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else if s = "d" then -2 else 1
  have hhead := (hE Heads.hypergeometric2F1 (by simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm.heads]) _ rfl)
  simp only [HeadInterpretation.GivesMeaning, Heads.hypergeometric2F1] at hhead
  have hbad : ¬ E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [1, 3 / 2, 5 / 2, 2] := by
    intro hv
    have hd := (hhead ([1, 3 / 2, 5 / 2, 2] : List ℝ)).2.1 hv
    rcases hd with ⟨_, _, hcut | hpoly⟩ | ⟨hpar, _, _⟩
    · exact (show ¬ ((2 : ℝ) < 1) from by norm_num) hcut
    · exact one_not_nonpositive_real hpoly
    · norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hpar
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, half_not_int, neg_half_not_int, not_exists]
  · have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < x :=
      (show ContinuousAt (fun x : ℝ => x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hB : ∀ᶠ x : ℝ in 𝓝 1, 1 + -2 * x ≠ 0 :=
      (show ContinuousAt (fun x : ℝ => 1 + -2 * x) 1 by fun_prop).eventually_mem ((isOpen_compl_singleton.mem_nhds (by norm_num)))
    filter_upwards [hx, hB] with x hx hB
    real_defined [r, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hx, hB, neg_one_is_int, zpow_ofNat, pow_one]
    exact Or.inr (by simpa only [neg_mul, one_mul] using hB)
  · real_defined [r, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hbad, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
      Complex.one_cpow, Complex.cpow_one, Complex.inv_re, Complex.inv_im]

/-- At `x = 1`, the source is defined but the nonterminating head is on the cut. -/
theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors_not_holds_complex :
    ¬ rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else if s = "d" then -2 else 1
  have hhead := (hE Heads.hypergeometric2F1 (by simp [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm.heads]) _ rfl)
  simp only [HeadInterpretation.GivesMeaning, Heads.hypergeometric2F1] at hhead
  have hbad : ¬ E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [1, 3 / 2, 5 / 2, 2] := by
    intro hv
    have hd := (hhead ([1, 3 / 2, 5 / 2, 2] : List ℂ)).2.1 hv
    rcases hd with ⟨_, _, hcut | hpoly⟩ | ⟨hpar, _, _⟩
    · exact (show ¬ (1 - (2 : ℂ) ∈ Complex.slitPlane) from by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]) hcut
    · exact one_not_nonpositive_complex hpoly
    · norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hpar
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE).2.2
  · complex_defined [r, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, complex_half_not_int, complex_neg_half_not_int, not_exists]
  · have hx : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => x) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hB : ∀ᶠ x : ℂ in 𝓝 1, 1 + -2 * x ≠ 0 :=
      (show ContinuousAt (fun x : ℂ => 1 + -2 * x) 1 by fun_prop).eventually_mem ((isOpen_compl_singleton.mem_nhds (by norm_num)))
    filter_upwards [hx, hB] with x hx hB
    complex_defined [r, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, hx, hB, neg_one_is_int, zpow_ofNat, pow_one]
    exact Or.inr (by simpa only [neg_mul, one_mul] using hB)
  · complex_defined [r, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, hbad, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
      Complex.one_cpow, Complex.cpow_one, Complex.inv_re, Complex.inv_im]

/-- Lower a binomial order without ever taking a value on the Gauss cut. -/
def rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors with shape := .antiderivRec} (.right (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) .factor) "c" "d" (.var "x") (.var "n")

def rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_complex :
    rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The release formula without an auxiliary-domain guard. -/
def rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors : CalculusRule :=
  {rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm with
    id := "integration.rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors"
    offCutReal := []
    offCutComplex := []
    excluded := []
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "m"))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "m")), (.app2 .add (.var "n") (.int 1)), (.app2 .add (.var "n") (.int 2)), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1)))))])))
    conditions := [.nint (.var "n"),
      .or (.int (.var "m")) (.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0)),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0)] }

noncomputable def rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads : List HeadSemantics := rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm.heads

/-- At `x = 1`, the source is defined but the nonterminating head is on the cut. -/
theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then -1 else if s = "n" then -(1 / 2) else 1
  have hhead := (hE Heads.hypergeometric2F1 (by simp [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm.heads]) _ rfl)
  simp only [HeadInterpretation.GivesMeaning, Heads.hypergeometric2F1] at hhead
  have hbad : ¬ E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [1, 1 / 2, 3 / 2, 2] := by
    intro hv
    have hd := (hhead ([1, 1 / 2, 3 / 2, 2] : List ℝ)).2.1 hv
    rcases hd with ⟨_, _, hcut | hpoly⟩ | ⟨hpar, _, _⟩
    · exact (show ¬ ((2 : ℝ) < 1) from by norm_num) hcut
    · exact one_not_nonpositive_real hpoly
    · norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hpar
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, half_not_int, neg_half_not_int, not_exists]
  · have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < x :=
      (show ContinuousAt (fun x : ℝ => x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hB : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [hx, hB] with x hx hB
    real_defined [r, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hx, hB, neg_one_is_int, zpow_ofNat, pow_one]
  · real_defined [r, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hbad, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
      Complex.one_cpow, Complex.cpow_one, Complex.inv_re, Complex.inv_im]

/-- At `x = 1`, the source is defined but the nonterminating head is on the cut. -/
theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors_not_holds_complex :
    ¬ rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then -1 else if s = "n" then -(1 / 2) else 1
  have hhead := (hE Heads.hypergeometric2F1 (by simp [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm.heads]) _ rfl)
  simp only [HeadInterpretation.GivesMeaning, Heads.hypergeometric2F1] at hhead
  have hbad : ¬ E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [1, 1 / 2, 3 / 2, 2] := by
    intro hv
    have hd := (hhead ([1, 1 / 2, 3 / 2, 2] : List ℂ)).2.1 hv
    rcases hd with ⟨_, _, hcut | hpoly⟩ | ⟨hpar, _, _⟩
    · exact (show ¬ (1 - (2 : ℂ) ∈ Complex.slitPlane) from by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]) hcut
    · exact one_not_nonpositive_complex hpoly
    · norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hpar
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE).2.2
  · complex_defined [r, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, complex_half_not_int, complex_neg_half_not_int, not_exists]
  · have hx : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => x) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hB : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hx, hB] with x hx hB
    complex_defined [r, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, hx, hB, neg_one_is_int, zpow_ofNat, pow_one]
  · complex_defined [r, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, hbad, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
      Complex.one_cpow, Complex.cpow_one, Complex.inv_re, Complex.inv_im]

/-- Lower a binomial order without ever taking a value on the Gauss cut. -/
def rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors with shape := .antiderivRec} (.right (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) .factor) "c" "d" (.var "x") (.var "n")

def rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_complex :
    rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The order split covers the written source even where the displayed head has no value. -/
theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.real rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads from hypergeometric2F1_allHeadsHaveMeaning_real)
  let r := rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else if s = "d" then -2 else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, half_not_int, neg_half_not_int, not_exists]
  · simp only [CoverageReading.real]
    have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < x :=
      (show ContinuousAt (fun x : ℝ => x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hB : ∀ᶠ x : ℝ in 𝓝 1, 1 + -2 * x ≠ 0 :=
      (show ContinuousAt (fun x : ℝ => 1 + -2 * x) 1 by fun_prop).eventually_mem ((isOpen_compl_singleton.mem_nhds (by norm_num)))
    filter_upwards [hx, hB] with x hx hB
    real_defined [r, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hx, hB, neg_one_is_int, zpow_ofNat, pow_one]
    exact Or.inr (by simpa only [neg_mul, one_mul] using hB)
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The order split covers the written source even where the displayed head has no value. -/
theorem rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads [rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads from hypergeometric2F1_allHeadsHaveMeaning_complex)
  let r := rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else if s = "d" then -2 else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.complex]
    complex_defined [r, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, complex_half_not_int, complex_neg_half_not_int, not_exists]
  · simp only [CoverageReading.complex]
    have hx : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => x) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hB : ∀ᶠ x : ℂ in 𝓝 1, 1 + -2 * x ≠ 0 :=
      (show ContinuousAt (fun x : ℂ => 1 + -2 * x) 1 by fun_prop).eventually_mem ((isOpen_compl_singleton.mem_nhds (by norm_num)))
    filter_upwards [hx, hB] with x hx hB
    complex_defined [r, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule044XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, hx, hB, neg_one_is_int, zpow_ofNat, pow_one]
    exact Or.inr (by simpa only [neg_mul, one_mul] using hB)
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The order split covers the written source even where the displayed head has no value. -/
theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.real rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads from hypergeometric2F1_allHeadsHaveMeaning_real)
  let r := rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then -1 else if s = "n" then -(1 / 2) else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, half_not_int, neg_half_not_int, not_exists]
  · simp only [CoverageReading.real]
    have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < x :=
      (show ContinuousAt (fun x : ℝ => x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hB : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [hx, hB] with x hx hB
    real_defined [r, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hx, hB, neg_one_is_int, zpow_ofNat, pow_one]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The order split covers the written source even where the displayed head has no value. -/
theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors.heads from hypergeometric2F1_allHeadsHaveMeaning_complex)
  let r := rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then -1 else if s = "n" then -(1 / 2) else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.complex]
    complex_defined [r, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, complex_half_not_int, complex_neg_half_not_int, not_exists]
  · simp only [CoverageReading.complex]
    have hx : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => x) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hB : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hx, hB] with x hx hB
    complex_defined [r, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormOnWrittenSelectors, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, hx, hB, neg_one_is_int, zpow_ofNat, pow_one]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi
