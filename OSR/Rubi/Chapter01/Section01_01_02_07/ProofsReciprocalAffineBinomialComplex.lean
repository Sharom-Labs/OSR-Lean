module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRule039
public import OSR.Toolkit.ReciprocalAffineRule
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.QuarticRootFactors

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def reciprocalAffineSample (n : String) : ℂ :=
  if n = "n" then -3 else if n = "p" then 1/2 else 1

private theorem eventually_slit_at_zero (g : ℂ → ℂ) (hg : ContinuousAt g 0)
    (h0 : g 0 ∈ Complex.slitPlane) : ∀ᶠ v in 𝓝 0, g v ∈ Complex.slitPlane :=
  hg (Complex.isOpen_slitPlane.mem_nhds h0)

def reciprocalBinomialNames : ReciprocalAffineNames := ⟨"a", none, "b", "c", "d", "n"⟩

private theorem reciprocal_binomial_sample_body (E : HeadInterpretation ℂ) :
    ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update reciprocalAffineSample "x" x) reciprocalBinomialNames.body := by
  have hL := eventually_slit_at_zero (fun x => 1 + x) (by fun_prop) (by norm_num)
  have hQ := eventually_slit_at_zero (fun x => 1 + x ^ 2) (by fun_prop) (by norm_num)
  filter_upwards [hL,hQ] with x hx hq
  change 1 + x ∈ Complex.slitPlane at hx
  change 1 + x ^ 2 ∈ Complex.slitPlane at hq
  simp [reciprocalAffineSample, reciprocalBinomialNames, ReciprocalAffineNames.body, ReciprocalAffineNames.linear,
    ReciprocalAffineNames.quadratic, ReciprocalAffineNames.a, ReciprocalAffineNames.c, ReciprocalAffineNames.d,
    ReciprocalAffineNames.e, ReciprocalAffineNames.m, DefinedWithPowers, evalWithPowers,
    PowerExtension.complexWithHeads, Complex.cpow_ofNat, hx,hq]

private theorem reciprocal_binomial_sample_chart (E : HeadInterpretation ℂ) :
    ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update reciprocalAffineSample "x" x)
      (undefinedOnBranchCutsOf reciprocalBinomialNames.body [reciprocalBinomialNames.cut]) := by
  let g := fun x : ℂ => 1 - (-2 * ((1+x)⁻¹ - (1 / 2))^2 / (1 / 2))
  have ht : ContinuousAt (fun x : ℂ => 1+x) 0 := by fun_prop
  have hg : ContinuousAt g 0 := by
    have h₁ := (ht.inv₀ (by norm_num)).sub (show ContinuousAt (fun _ : ℂ => (1 / 2)) 0 from continuousAt_const)
    exact (((h₁.pow 2).const_mul (-2)).div_const (1 / 2)).const_sub 1
  have hc := eventually_slit_at_zero g hg (by norm_num [g, Complex.mem_slitPlane_iff, Complex.div_re,
    Complex.normSq_apply, Complex.inv_re, Complex.inv_im])
  have hl := ht.eventually_ne (by norm_num : (1:ℂ) + 0 ≠ 0)
  filter_upwards [hc,hl,reciprocal_binomial_sample_body E] with x hx hl hb
  apply (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2
  refine ⟨hb, ?_⟩
  intro u hu
  obtain rfl := List.mem_singleton.1 hu
  norm_num [reciprocalAffineSample, reciprocalBinomialNames, ReciprocalAffineNames.cut, ReciprocalAffineNames.argument,
    ReciprocalAffineNames.centered, ReciprocalAffineNames.centralValue, ReciprocalAffineNames.resultant,
    ReciprocalAffineNames.linearTerm, ReciprocalAffineNames.linear, ReciprocalAffineNames.a, ReciprocalAffineNames.b,
    ReciprocalAffineNames.c, ReciprocalAffineNames.d, ReciprocalAffineNames.e, DefinedWithPowers, evalWithPowers,
    PowerExtension.complexWithHeads, Complex.cpow_ofNat, hl, Complex.cpow_neg_one]
  convert hx using 1
  dsimp [g]
  congr 1
  ring

/-- All coefficients are `1`, with powers `-3` and `1/2` at `x = 0`.
The original result takes the square root of `-1`. -/
theorem rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm_not_holds_off_all_cuts :
    ¬CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm.heads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm .complex := by
  intro h
  obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hc : ∀ c ∈ rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      reciprocalAffineSample c := by
    norm_num [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm, reciprocalAffineSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff, one_half_ne_int]
  have bad := (h.2 E hE reciprocalAffineSample hc 0 (reciprocal_binomial_sample_body E)).1.self_of_nhds
  norm_num [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm, reciprocalAffineSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, PowerExtension.complexWithHeads, complex_root_two_defined_iff,
    Complex.mem_slitPlane_iff, Complex.cpow_ofNat] at bad

/-- A form with fixed hypergeometric parameters `1/2` and `3/2`; no
square root of the discriminant is needed. -/
def rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineComplexForm : CalculusRule :=
  reciprocalBinomialNames.chart rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm

def rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineComplexForm.heads : List HeadSemantics := rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm.heads

theorem rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineComplexForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineComplexForm.heads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineComplexForm .complex := .of_off_all_cuts (by decide) <| by
  exact reciprocalBinomialNames.holds_complex rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm rfl rfl rfl rfl
    (by simp [reciprocalBinomialNames])
    (by simp [reciprocalBinomialNames, ReciprocalAffineNames.e, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm])
    (by simp [reciprocalBinomialNames, ReciprocalAffineNames.powerRelation, ReciprocalAffineNames.m, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm])

/-- The replacement is defined at the same sample as the counterexample. -/
theorem rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineComplexForm_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ, (∀ c ∈ rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineComplexForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineComplexForm.body rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineComplexForm.offCutComplex) := by
  refine ⟨reciprocalAffineSample, ?_, reciprocal_binomial_sample_chart E⟩
  norm_num [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineComplexForm, ReciprocalAffineNames.chart, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm, reciprocalBinomialNames, ReciprocalAffineNames.centralValue,
    ReciprocalAffineNames.resultant, ReciprocalAffineNames.linearTerm, ReciprocalAffineNames.a, ReciprocalAffineNames.b,
    ReciprocalAffineNames.c, ReciprocalAffineNames.d, ReciprocalAffineNames.e, reciprocalAffineSample,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff, one_half_ne_int]

private def reciprocalTerminatingSample (n : String) : ℂ :=
  if n = "n" then -4 else if n = "b" then -(1/2) else 1

/-- Positive integral quadratic exponent terminates the series, so this
chart has no branch cut beyond those of the integrand. -/
def rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineTerminatingComplexForm : CalculusRule :=
  reciprocalBinomialNames.chart rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm true

def rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineTerminatingComplexForm.heads : List HeadSemantics := rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm.heads

theorem rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineTerminatingComplexForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineTerminatingComplexForm.heads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineTerminatingComplexForm .complex := .of_off_all_cuts (by decide) <| by
  exact reciprocalBinomialNames.holds_complex rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm rfl rfl rfl rfl
    (by simp [reciprocalBinomialNames])
    (by simp [reciprocalBinomialNames, ReciprocalAffineNames.e, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm])
    (by simp [reciprocalBinomialNames, ReciprocalAffineNames.powerRelation, ReciprocalAffineNames.m, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm]) true

/-- At `x = 0`, both integrand bases are `1` and `1-z = -1`:
the terminating series still has a value on the usual cut. -/
theorem rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineTerminatingComplexForm_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ, (∀ c ∈ rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineTerminatingComplexForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x) rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineTerminatingComplexForm.body := by
  refine ⟨reciprocalTerminatingSample, ?_, ?_⟩
  · norm_num [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineTerminatingComplexForm, ReciprocalAffineNames.chart, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm, reciprocalBinomialNames,
      ReciprocalAffineNames.centralValue, ReciprocalAffineNames.resultant, ReciprocalAffineNames.linearTerm,
      ReciprocalAffineNames.a, ReciprocalAffineNames.b, ReciprocalAffineNames.c, ReciprocalAffineNames.d,
      ReciprocalAffineNames.e, reciprocalTerminatingSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_ofNat, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, intValue?_eq_some_iff]
  · have hL := eventually_slit_at_zero (fun x => 1+x) (by fun_prop) (by norm_num)
    have hQ := eventually_slit_at_zero (fun x => 1 + (-(1/2))*x^2) (by fun_prop) (by norm_num)
    filter_upwards [hL,hQ] with x hx hq
    change 1+x ∈ Complex.slitPlane at hx
    change 1 + (-(1/2))*x^2 ∈ Complex.slitPlane at hq
    simp [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedFormReciprocalAffineTerminatingComplexForm, ReciprocalAffineNames.chart, rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm, reciprocalTerminatingSample,
      DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_ofNat, hx,hq]
    left
    simpa only [one_div, neg_mul, neg_one_mul] using hq

private def reciprocalLogPoleSample (s : String) : ℂ :=
  if s = "n" then -1 else if s = "p" then -(1/2) else if s = "b" then -1 else if s = "c" then 2 else 1

/-- At `x = 0` the input is defined with linear exponent `-1`; the displayed result divides by its successor. -/
theorem rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm_not_holds_complex :
    ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm.heads rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm .complex := by
  intro h
  obtain ⟨E,hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hc : ∀ c ∈ rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      reciprocalLogPoleSample c := by
    norm_num [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm, reciprocalLogPoleSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff, one_half_ne_int]
  have hK : rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm.ConstantsAreOffCuts E reciprocalLogPoleSample := by
    constants_off_cuts [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm, reciprocalLogPoleSample, complex_sqrt_one, Complex.cpow_two]
  have hQ : ∀ᶠ x : ℂ in 𝓝 0, 1 - x^2 ∈ Complex.slitPlane :=
    (show ContinuousAt (fun x : ℂ => 1 - x^2) 0 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  have hL : ∀ᶠ x : ℂ in 𝓝 0, 2 + x ∈ Complex.slitPlane :=
    eventually_slit_at_zero (fun x => 2 + x) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])
  have hF : ∀ᶠ x in 𝓝 0, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update reciprocalLogPoleSample "x" x) rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm.body := by
    filter_upwards [hQ, hL] with x hx hl
    simp [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm, reciprocalLogPoleSample, DefinedWithPowers, evalWithPowers,
      PowerExtension.complexWithHeads, Complex.cpow_ofNat, sub_eq_add_neg, hx, hl]
    exact Or.inl (by simpa [sub_eq_add_neg] using hx)
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE reciprocalLogPoleSample hK hc 0 hF).1.self_of_nhds
  norm_num [rubi01_01_02_07Rule039LinearPowerTimesQuadraticBinomialPowerClosedForm, reciprocalLogPoleSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, PowerExtension.complexWithHeads, complex_root_two_defined_iff,
    Complex.mem_slitPlane_iff, Complex.cpow_ofNat, complex_sqrt_one, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply, Function.update] at bad


end OSR.Rubi
