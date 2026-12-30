module

public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules064To065AndVersion4_16Rules056To057
public import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section

/-! # Closed forms with a vanishing affine coefficient -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology
open OSR.Toolkit.BinomialOrderSplitting

private theorem half_not_integer (k : ℤ) : (1 / 2 : ℝ) ≠ k := by
  intro h
  have hk : (2 : ℝ) * (k : ℝ) = 1 := by linarith
  have : 2 * k = 1 := by exact_mod_cast hk
  omega

private theorem neg_half_not_integer (k : ℤ) : (-(1 / 2) : ℝ) ≠ k := by
  intro h
  exact half_not_integer (-k) (by simpa using congrArg Neg.neg h)

private theorem complex_half_not_integer (k : ℤ) : (1 / 2 : ℂ) ≠ k := by
  intro h
  exact half_not_integer k (by simpa [Complex.div_re, Complex.normSq_apply] using congrArg Complex.re h)

private theorem complex_neg_half_not_integer (k : ℤ) : (-(1 / 2) : ℂ) ≠ k := by
  intro h
  exact neg_half_not_integer k (by simpa [Complex.div_re, Complex.normSq_apply] using congrArg Complex.re h)

/-- The written closed form before adding any nonzero-determinant guard. -/
def rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule065ThreeLinearPowersClosedForm with
    id := rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:65"
    offCutReal := []
    offCutComplex := []
    excluded := []
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "n")))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))])))
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
      .nint (.var "n"),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)] }

noncomputable def rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.heads

/-- A written affine divisor is zero at a regular source point. -/
theorem rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "m" ∨ s = "n" then -(1 / 2) else if s = "p" then -1 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Rule065ThreeLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, neg_half_not_integer, not_exists]
  · have h1 : ∀ᶠ x : ℝ in 𝓝 0, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 0 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have h2 : ∀ᶠ x : ℝ in 𝓝 0, 0 < 2 + x :=
      (show ContinuousAt (fun x : ℝ => 2 + x) 0 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [h1, h2] with x h1 h2
    real_defined [r, rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Rule065ThreeLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, h1, h2]
  · real_defined [r, rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Rule065ThreeLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff]

/-- Replace the exceptional closed form by a reduction that splits one affine power. -/
def rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAsPrinted with shape := .antiderivRec}
    (.left (.left .factor (.pow (binomial "c" "d" (.var "x")) (.var "n"))) (.pow (binomial "e" "f" (.var "x")) (.var "p"))) "a" "b" (.var "x") (.var "m")

def rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule065ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The written closed form before adding any nonzero-determinant guard. -/
def rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm with
    id := rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:56"
    offCutReal := []
    offCutComplex := []
    excluded := []
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))])))
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
      .int (.var "n"),
      .gt (.int 0) (.var "n"),
      .or (.nint (.var "m")) (.ge (.var "m") (.int 0)),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)] }

noncomputable def rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm.heads

/-- A written affine divisor is zero at a regular source point. -/
theorem rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else if s = "p" then -(3 / 2) else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, half_not_integer, not_exists]
  · have h1 : ∀ᶠ x : ℝ in 𝓝 0, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 0 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [h1] with x h1
    real_defined [r, rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, h1]
  · real_defined [r, rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff]

/-- A written affine divisor is zero at a regular source point. -/
theorem rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "m" then 1 / 2 else if s = "n" then -1 else if s = "p" then -(3 / 2) else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_ (h.2 E hE).2.2
  · complex_defined [r, rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, complex_half_not_integer, not_exists]
  · have h1 : ∀ᶠ x : ℂ in 𝓝 0, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 0 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]))
    filter_upwards [h1] with x h1
    complex_defined [r, rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, h1]
  · complex_defined [r, rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff]

/-- Replace the exceptional closed form by a reduction that splits one affine power. -/
def rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrinted with shape := .antiderivRec}
    (.left (.left .factor (.pow (binomial "c" "d" (.var "x")) (.var "n"))) (.pow (binomial "e" "f" (.var "x")) (.var "p"))) "a" "b" (.var "x") (.var "m")

def rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting_holds_complex :
    rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The written closed form before adding any nonzero-determinant guard. -/
def rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm with
    id := rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:57"
    offCutReal := []
    offCutComplex := []
    excluded := []
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "n")))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))])))
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
      .nint (.var "n"),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)] }

noncomputable def rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm.heads

/-- A written affine divisor is zero at a regular source point. -/
theorem rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "m" ∨ s = "n" then -(1 / 2) else if s = "p" then -1 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, neg_half_not_integer, not_exists]
  · have h1 : ∀ᶠ x : ℝ in 𝓝 0, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 0 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have h2 : ∀ᶠ x : ℝ in 𝓝 0, 0 < 2 + x :=
      (show ContinuousAt (fun x : ℝ => 2 + x) 0 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [h1, h2] with x h1 h2
    real_defined [r, rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, h1, h2]
  · real_defined [r, rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff]

/-- A written affine divisor is zero at a regular source point. -/
theorem rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "m" ∨ s = "n" then -(1 / 2) else if s = "p" then -1 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_ (h.2 E hE).2.2
  · complex_defined [r, rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, complex_neg_half_not_integer, not_exists]
  · have h1 : ∀ᶠ x : ℂ in 𝓝 0, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 0 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]))
    have h2 : ∀ᶠ x : ℂ in 𝓝 0, 2 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 2 + x) 0 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]))
    filter_upwards [h1, h2] with x h1 h2
    complex_defined [r, rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, h1, h2]
  · complex_defined [r, rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff]

/-- Replace the exceptional closed form by a reduction that splits one affine power. -/
def rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrinted with shape := .antiderivRec}
    (.left (.left .factor (.pow (binomial "c" "d" (.var "x")) (.var "n"))) (.pow (binomial "e" "f" (.var "x")) (.var "p"))) "a" "b" (.var "x") (.var "m")

def rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting_holds_complex :
    rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

end OSR.Rubi
