module

public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules073To078AndVersion4_16Rules061To066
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

private theorem complex_half_not_integer (k : ℤ) : (1 / 2 : ℂ) ≠ k := by
  intro h
  exact half_not_integer k (by simpa [Complex.div_re, Complex.normSq_apply] using congrArg Complex.re h)

/-- The written closed form before adding any nonzero-determinant guard. -/
def rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm with
    id := rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:74"
    offCutReal := []
    offCutComplex := []
    excluded := []
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.int (-1)) (.var "m")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "n") (.int 2)), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))])))
    conditions := [.nint (.var "m"),
      .nint (.var "n"),
      .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0),
      .or (.int (.var "p")) (.gt (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.int 0)),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)] }

noncomputable def rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm.heads

/-- A written affine divisor is zero at a regular source point. -/
theorem rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "d" ∨ s = "f" then -1 else if s = "m" ∨ s = "n" then 1 / 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 / 2) ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, half_not_integer, not_exists]
  · have h1 : ∀ᶠ x : ℝ in 𝓝 (1 / 2), 0 < x :=
      (show ContinuousAt (fun x : ℝ => x) (1 / 2) by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have h2 : ∀ᶠ x : ℝ in 𝓝 (1 / 2), 0 < 1 + -1 * x :=
      (show ContinuousAt (fun x : ℝ => 1 + -1 * x) (1 / 2) by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [h1, h2] with x h1 h2
    real_defined [r, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, h1, h2]
    have h : x < 1 := by linarith
    exact ⟨Or.inl h, Or.inl h⟩
  · real_defined [r, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff]

/-- A written affine divisor is zero at a regular source point. -/
theorem rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "d" ∨ s = "f" then -1 else if s = "m" ∨ s = "n" then 1 / 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 / 2) ?_ ?_ ?_ (h.2 E hE).2.2
  · complex_defined [r, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, complex_half_not_integer, not_exists]
  · have h1 : ∀ᶠ x : ℂ in 𝓝 (1 / 2), x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => x) (1 / 2) by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]))
    have h2 : ∀ᶠ x : ℂ in 𝓝 (1 / 2), 1 + -1 * x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + -1 * x) (1 / 2) by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]))
    filter_upwards [h1, h2] with x h1 h2
    complex_defined [r, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, h1, h2]
    have h : 1 + -x ∈ Complex.slitPlane := by simpa only [neg_one_mul] using h2
    exact ⟨Or.inl h, Or.inl h⟩
  · complex_defined [r, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted, rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff]

/-- Replace the exceptional closed form by a reduction that splits one affine power. -/
def rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrinted with shape := .antiderivRec}
    (.left (.right (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) .factor) (.pow (binomial "e" "f" (.var "x")) (.var "p"))) "c" "d" (.var "x") (.var "n")

def rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting_holds_complex :
    rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule074XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The written closed form before adding any nonzero-determinant guard. -/
def rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule076ThreeLinearPowersClosedForm with
    id := rubi01_01_01_03Rule076ThreeLinearPowersClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:76"
    offCutReal := []
    offCutComplex := []
    excluded := []
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))])))
    conditions := [.nint (.var "m"),
      .nint (.var "n"),
      .int (.var "p"),
      .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)] }

noncomputable def rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_01_01_03Rule076ThreeLinearPowersClosedForm.heads

/-- A written affine divisor is zero at a regular source point. -/
theorem rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "m" ∨ s = "n" then 1 / 2 else if s = "p" then -1 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Rule076ThreeLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, half_not_integer, not_exists]
  · have h1 : ∀ᶠ x : ℝ in 𝓝 0, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 0 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have h2 : ∀ᶠ x : ℝ in 𝓝 0, 0 < 2 + x :=
      (show ContinuousAt (fun x : ℝ => 2 + x) 0 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [h1, h2] with x h1 h2
    real_defined [r, rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Rule076ThreeLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, h1, h2]
  · real_defined [r, rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Rule076ThreeLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff]

/-- A written affine divisor is zero at a regular source point. -/
theorem rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "m" ∨ s = "n" then 1 / 2 else if s = "p" then -1 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_ (h.2 E hE).2.2
  · complex_defined [r, rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Rule076ThreeLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, complex_half_not_integer, not_exists]
  · have h1 : ∀ᶠ x : ℂ in 𝓝 0, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 0 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]))
    have h2 : ∀ᶠ x : ℂ in 𝓝 0, 2 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 2 + x) 0 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]))
    filter_upwards [h1, h2] with x h1 h2
    complex_defined [r, rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Rule076ThreeLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, h1, h2]
  · complex_defined [r, rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Rule076ThreeLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff]

/-- Replace the exceptional closed form by a reduction that splits one affine power. -/
def rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrinted with shape := .antiderivRec}
    (.left (.left .factor (.pow (binomial "c" "d" (.var "x")) (.var "n"))) (.pow (binomial "e" "f" (.var "x")) (.var "p"))) "a" "b" (.var "x") (.var "m")

def rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting_holds_complex :
    rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule076ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The written closed form before adding any nonzero-determinant guard. -/
def rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm with
    id := rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:62"
    offCutReal := []
    offCutComplex := []
    excluded := []
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.int (-1)) (.var "m")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "n") (.int 2)), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))])))
    conditions := [.nint (.var "m"),
      .nint (.var "n"),
      .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0),
      .or (.int (.var "p")) (.gt (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.int 0)),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)] }

noncomputable def rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm.heads

/-- A written affine divisor is zero at a regular source point. -/
theorem rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "d" ∨ s = "f" then -1 else if s = "m" ∨ s = "n" then 1 / 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 / 2) ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, half_not_integer, not_exists]
  · have h1 : ∀ᶠ x : ℝ in 𝓝 (1 / 2), 0 < x :=
      (show ContinuousAt (fun x : ℝ => x) (1 / 2) by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have h2 : ∀ᶠ x : ℝ in 𝓝 (1 / 2), 0 < 1 + -1 * x :=
      (show ContinuousAt (fun x : ℝ => 1 + -1 * x) (1 / 2) by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [h1, h2] with x h1 h2
    real_defined [r, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, h1, h2]
    have h : x < 1 := by linarith
    exact ⟨Or.inl h, Or.inl h⟩
  · real_defined [r, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff]

/-- A written affine divisor is zero at a regular source point. -/
theorem rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "d" ∨ s = "f" then -1 else if s = "m" ∨ s = "n" then 1 / 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 / 2) ?_ ?_ ?_ (h.2 E hE).2.2
  · complex_defined [r, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, complex_half_not_integer, not_exists]
  · have h1 : ∀ᶠ x : ℂ in 𝓝 (1 / 2), x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => x) (1 / 2) by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]))
    have h2 : ∀ᶠ x : ℂ in 𝓝 (1 / 2), 1 + -1 * x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + -1 * x) (1 / 2) by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]))
    filter_upwards [h1, h2] with x h1 h2
    complex_defined [r, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, h1, h2]
    have h : 1 + -x ∈ Complex.slitPlane := by simpa only [neg_one_mul] using h2
    exact ⟨Or.inl h, Or.inl h⟩
  · complex_defined [r, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff]

/-- Replace the exceptional closed form by a reduction that splits one affine power. -/
def rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrinted with shape := .antiderivRec}
    (.left (.right (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m")) .factor) (.pow (binomial "e" "f" (.var "x")) (.var "p"))) "c" "d" (.var "x") (.var "n")

def rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting_holds_complex :
    rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule062XPowerTimesTwoLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The written closed form before adding any nonzero-determinant guard. -/
def rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm with
    id := rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:64"
    offCutReal := []
    offCutComplex := []
    excluded := []
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "n"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.app2 .mul (.int (-1)) (.var "n")), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))])))
    conditions := [.nint (.var "m"),
      .nint (.var "n"),
      .int (.var "p"),
      .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "p") (.int 0)] }

noncomputable def rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm.heads

/-- A written affine divisor is zero at a regular source point. -/
theorem rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "m" ∨ s = "n" then 1 / 2 else if s = "p" then -1 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [r, rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, half_not_integer, not_exists]
  · have h1 : ∀ᶠ x : ℝ in 𝓝 0, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 0 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have h2 : ∀ᶠ x : ℝ in 𝓝 0, 0 < 2 + x :=
      (show ContinuousAt (fun x : ℝ => 2 + x) 0 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [h1, h2] with x h1 h2
    real_defined [r, rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff, h1, h2]
  · real_defined [r, rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm, env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff]

/-- A written affine divisor is zero at a regular source point. -/
theorem rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "m" ∨ s = "n" then 1 / 2 else if s = "p" then -1 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env 0 ?_ ?_ ?_ (h.2 E hE).2.2
  · complex_defined [r, rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, complex_half_not_integer, not_exists]
  · have h1 : ∀ᶠ x : ℂ in 𝓝 0, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 0 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]))
    have h2 : ∀ᶠ x : ℂ in 𝓝 0, 2 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 2 + x) 0 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]))
    filter_upwards [h1, h2] with x h1 h2
    complex_defined [r, rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff, h1, h2]
  · complex_defined [r, rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted, rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedForm, env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff]

/-- Replace the exceptional closed form by a reduction that splits one affine power. -/
def rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrinted with shape := .antiderivRec}
    (.left (.left .factor (.pow (binomial "c" "d" (.var "x")) (.var "n"))) (.pow (binomial "e" "f" (.var "x")) (.var "p"))) "a" "b" (.var "x") (.var "m")

def rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting_holds_complex :
    rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule064ThreeLinearPowersClosedFormAsPrintedByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

end OSR.Rubi
