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
def rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors : CalculusRule :=
  {rubi01_01_01_02Rule048TwoLinearPowersClosedForm with
    id := "integration.rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:48"
    offCutReal := []
    offCutComplex := []
    excluded := []
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.pow (.var "b") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "n")), (.app2 .add (.var "m") (.int 1)), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))])))
    conditions := [.nint (.var "m"),
      .int (.var "n"),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0)] }

noncomputable def rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors.heads : List HeadSemantics := rubi01_01_01_02Rule048TwoLinearPowersClosedForm.heads

/-- At `x = 1`, the source is defined but the nonterminating head is on the cut. -/
theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors_on_cut_not_holds_real :
    ¬ rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else if s = "c" then 1 / 2 else 1
  have hhead := (hE Heads.hypergeometric2F1 (by simp [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors.heads, rubi01_01_01_02Rule048TwoLinearPowersClosedForm.heads]) _ rfl)
  simp only [HeadInterpretation.GivesMeaning, Heads.hypergeometric2F1] at hhead
  have hbad : ¬ E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [1, 3 / 2, 5 / 2, 4] := by
    intro hv
    have hd := (hhead ([1, 3 / 2, 5 / 2, 4] : List ℝ)).2.1 hv
    rcases hd with ⟨_, _, hcut | hpoly⟩ | ⟨hpar, _, _⟩
    · exact (show ¬ ((4 : ℝ) < 1) from by norm_num) hcut
    · exact one_not_nonpositive_real hpoly
    · norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hpar
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, half_not_int, neg_half_not_int, not_exists]
  · have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hB : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 / 2 + x :=
      (show ContinuousAt (fun x : ℝ => 1 / 2 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [hx, hB] with x hx hB
    real_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hx, hB, neg_one_is_int, zpow_ofNat, pow_one]
  · real_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hbad, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
      Complex.one_cpow, Complex.cpow_one, Complex.inv_re, Complex.inv_im]

/-- At a regular source point, the written determinant is zero. -/
theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, half_not_int, neg_half_not_int, not_exists]
  · have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [hx] with x hx
    real_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hx]
  · real_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
      Complex.one_cpow, Complex.cpow_one, Complex.inv_re, Complex.inv_im]

/-- At `x = 1`, the source is defined but the nonterminating head is on the cut. -/
theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors_on_cut_not_holds_complex :
    ¬ rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else if s = "c" then 1 / 2 else 1
  have hhead := (hE Heads.hypergeometric2F1 (by simp [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors.heads, rubi01_01_01_02Rule048TwoLinearPowersClosedForm.heads]) _ rfl)
  simp only [HeadInterpretation.GivesMeaning, Heads.hypergeometric2F1] at hhead
  have hbad : ¬ E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [1, 3 / 2, 5 / 2, 4] := by
    intro hv
    have hd := (hhead ([1, 3 / 2, 5 / 2, 4] : List ℂ)).2.1 hv
    rcases hd with ⟨_, _, hcut | hpoly⟩ | ⟨hpar, _, _⟩
    · exact (show ¬ (1 - (4 : ℂ) ∈ Complex.slitPlane) from by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]) hcut
    · exact one_not_nonpositive_complex hpoly
    · norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hpar
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE).2.2
  · complex_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, complex_half_not_int, complex_neg_half_not_int, not_exists]
  · have hx : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hB : ∀ᶠ x : ℂ in 𝓝 1, 1 / 2 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 / 2 + x) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hx, hB] with x hx hB
    complex_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, hx, hB, neg_one_is_int, zpow_ofNat, pow_one]
  · complex_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, hbad, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
      Complex.one_cpow, Complex.cpow_one, Complex.inv_re, Complex.inv_im]

/-- At a regular source point, the written determinant is zero. -/
theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors_not_holds_complex :
    ¬ rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE).2.2
  · complex_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, complex_half_not_int, complex_neg_half_not_int, not_exists]
  · have hx : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hx] with x hx
    complex_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, hx]
  · complex_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
      Complex.one_cpow, Complex.cpow_one, Complex.inv_re, Complex.inv_im]

/-- Lower a binomial order without ever taking a value on the Gauss cut. -/
def rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors with shape := .antiderivRec} (.right (.pow (binomial "a" "b" (.var "x")) (.var "m")) .factor) "c" "d" (.var "x") (.var "n")

def rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_complex :
    rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The release formula without an auxiliary-domain guard. -/
def rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors : CalculusRule :=
  {rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm with
    id := "integration.rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:30"
    offCutReal := []
    offCutComplex := []
    excluded := []
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.pow (.var "b") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "n")), (.app2 .add (.var "m") (.int 1)), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))])))
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .nint (.var "m"),
      .int (.var "n"),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0)] }

noncomputable def rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors.heads : List HeadSemantics := rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm.heads

/-- At `x = 1`, the source is defined but the nonterminating head is on the cut. -/
theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else if s = "c" then 1 / 2 else 1
  have hhead := (hE Heads.hypergeometric2F1 (by simp [rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors.heads, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm.heads]) _ rfl)
  simp only [HeadInterpretation.GivesMeaning, Heads.hypergeometric2F1] at hhead
  have hbad : ¬ E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [1, 3 / 2, 5 / 2, 4] := by
    intro hv
    have hd := (hhead ([1, 3 / 2, 5 / 2, 4] : List ℝ)).2.1 hv
    rcases hd with ⟨_, _, hcut | hpoly⟩ | ⟨hpar, _, _⟩
    · exact (show ¬ ((4 : ℝ) < 1) from by norm_num) hcut
    · exact one_not_nonpositive_real hpoly
    · norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hpar
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, half_not_int, neg_half_not_int, not_exists]
  · have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hB : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 / 2 + x :=
      (show ContinuousAt (fun x : ℝ => 1 / 2 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [hx, hB] with x hx hB
    real_defined [r, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hx, hB, neg_one_is_int, zpow_ofNat, pow_one]
  · real_defined [r, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hbad, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
      Complex.one_cpow, Complex.cpow_one, Complex.inv_re, Complex.inv_im]

/-- At `x = 1`, the source is defined but the nonterminating head is on the cut. -/
theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors_not_holds_complex :
    ¬ rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else if s = "c" then 1 / 2 else 1
  have hhead := (hE Heads.hypergeometric2F1 (by simp [rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors.heads, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm.heads]) _ rfl)
  simp only [HeadInterpretation.GivesMeaning, Heads.hypergeometric2F1] at hhead
  have hbad : ¬ E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [1, 3 / 2, 5 / 2, 4] := by
    intro hv
    have hd := (hhead ([1, 3 / 2, 5 / 2, 4] : List ℂ)).2.1 hv
    rcases hd with ⟨_, _, hcut | hpoly⟩ | ⟨hpar, _, _⟩
    · exact (show ¬ (1 - (4 : ℂ) ∈ Complex.slitPlane) from by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]) hcut
    · exact one_not_nonpositive_complex hpoly
    · norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hpar
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 1 ?_ ?_ ?_ (h.2 E hE).2.2
  · complex_defined [r, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, complex_half_not_int, complex_neg_half_not_int, not_exists]
  · have hx : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hB : ∀ᶠ x : ℂ in 𝓝 1, 1 / 2 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 / 2 + x) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hx, hB] with x hx hB
    complex_defined [r, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, hx, hB, neg_one_is_int, zpow_ofNat, pow_one]
  · complex_defined [r, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, hbad, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers,
      Complex.one_cpow, Complex.cpow_one, Complex.inv_re, Complex.inv_im]

/-- Lower a binomial order without ever taking a value on the Gauss cut. -/
def rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors with shape := .antiderivRec} (.right (.pow (binomial "a" "b" (.var "x")) (.var "m")) .factor) "c" "d" (.var "x") (.var "n")

def rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_complex :
    rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The determinant-free order split covers the entire written source. -/
theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors.heads
      [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.real rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors.heads from hypergeometric2F1_allHeadsHaveMeaning_real)
  let r := rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, half_not_int, neg_half_not_int, not_exists]
  · simp only [CoverageReading.real]
    have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [hx] with x hx
    real_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hx]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The determinant-free order split covers the entire written source. -/
theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors.heads
      [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors.heads from hypergeometric2F1_allHeadsHaveMeaning_complex)
  let r := rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.complex]
    complex_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, complex_half_not_int, complex_neg_half_not_int, not_exists]
  · simp only [CoverageReading.complex]
    have hx : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hx] with x hx
    complex_defined [r, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, hx]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The determinant-free order split covers the entire written source. -/
theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors.heads
      [rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.real rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors.heads from hypergeometric2F1_allHeadsHaveMeaning_real)
  let r := rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else if s = "c" then 1 / 2 else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, half_not_int, neg_half_not_int, not_exists]
  · simp only [CoverageReading.real]
    have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hB : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 / 2 + x :=
      (show ContinuousAt (fun x : ℝ => 1 / 2 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [hx, hB] with x hx hB
    real_defined [r, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm, env, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hx, hB, neg_one_is_int, zpow_ofNat, pow_one]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The determinant-free order split covers the entire written source. -/
theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors.heads
      [rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.complex rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors.heads from hypergeometric2F1_allHeadsHaveMeaning_complex)
  let r := rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors
  let env : String → ℂ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else if s = "c" then 1 / 2 else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.complex]
    complex_defined [r, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, complex_half_not_int, complex_neg_half_not_int, not_exists]
  · simp only [CoverageReading.complex]
    have hx : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hB : ∀ᶠ x : ℂ in 𝓝 1, 1 / 2 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 / 2 + x) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hx, hB] with x hx hB
    complex_defined [r, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnWrittenSelectors, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
      intValue?_eq_some_iff, Function.update, hx, hB, neg_one_is_int, zpow_ofNat, pow_one]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi
