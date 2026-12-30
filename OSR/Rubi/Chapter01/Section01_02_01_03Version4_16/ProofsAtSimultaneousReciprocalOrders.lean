module
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules038To042OfLinearPowerAndLinear
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules043To045OfLinearPowerAndLinearByReduction
public import OSR.Toolkit.AffineQuadraticReciprocals
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Coverage of affine–quadratic order balances

The printed balance `m + 2*p + 3 = 0` forces both orders to be minus one
at the pole of the printed `1/(p+1)`. The partial-fraction chart needs only
the already-written nonzero resultant, not the closed-form numerator balance.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open AffineQuadraticReciprocals

private def sample {𝕜 : Type} [Ring 𝕜] (binomial : Bool) (s : String) : 𝕜 :=
  if s = "p" ∨ s = "m" then -1
  else if binomial then (if s = "a" then 2 else if s = "f" then -2 else 1)
  else if s = "a" then 3 else if s = "b" ∨ s = "d" then 2
  else if s = "f" then -1 else 1

private theorem sample_near_real (a b d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < d + t ∧ 0 < a + b * t + t ^ 2 := by
  have hD : ContinuousAt (fun t : ℝ => d + t) 0 := by fun_prop
  have hQ : ContinuousAt (fun t : ℝ => a + b * t + t ^ 2) 0 := by fun_prop
  exact (hD.eventually (lt_mem_nhds (by simpa using hd))).and
    (hQ.eventually (lt_mem_nhds (by simpa using ha)))

private theorem sample_near_complex (a b d : ℂ) (ha : a ∈ Complex.slitPlane) (hd : d ∈ Complex.slitPlane) :
    ∀ᶠ t : ℂ in 𝓝 0, d + t ∈ Complex.slitPlane ∧ a + b * t + t ^ 2 ∈ Complex.slitPlane := by
  have hD : ContinuousAt (fun t : ℂ => d + t) 0 := by fun_prop
  have hQ : ContinuousAt (fun t : ℂ => a + b * t + t ^ 2) 0 := by fun_prop
  exact (hD.eventually (Complex.isOpen_slitPlane.mem_nhds (by simpa using hd))).and
    (hQ.eventually (Complex.isOpen_slitPlane.mem_nhds (by simpa using ha)))

local macro "read_coverage" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update,
    Real.rpow_natCast, Real.rpow_neg_one, Complex.cpow_natCast, Complex.cpow_neg_one, one_div] $loc)

/-- Split the rational integrand without dividing by `p + 1`. -/
def rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtReciprocalOrders : CalculusRule :=
  reciprocalSplit rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm (v "b") (quad (v "b")) (v "f") (v "g")

theorem rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtReciprocalOrders_holds_real :
    rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtReciprocalOrders.HoldsForAllExponents .real :=
  split_sound InterpretationLaws.real (v "b") (quad (v "b")) true (Or.inl ⟨rfl, rfl⟩)

theorem rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtReciprocalOrders_holds_complex :
    rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtReciprocalOrders.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| split_sound InterpretationLaws.complex (v "b") (quad (v "b")) true (Or.inl ⟨rfl, rfl⟩)

/-- Split the rational integrand without dividing by `p + 1`. -/
def rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtReciprocalOrders : CalculusRule :=
  reciprocalSplit rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm (i 0) (add (v "a") (mul (v "c") (sq (v "x")))) (v "f") (v "g")

theorem rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtReciprocalOrders_holds_real :
    rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtReciprocalOrders.HoldsForAllExponents .real :=
  split_sound InterpretationLaws.real (i 0) (add (v "a") (mul (v "c") (sq (v "x")))) true (Or.inr ⟨rfl, rfl⟩)

theorem rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtReciprocalOrders_holds_complex :
    rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtReciprocalOrders.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| split_sound InterpretationLaws.complex (i 0) (add (v "a") (mul (v "c") (sq (v "x")))) true (Or.inr ⟨rfl, rfl⟩)

/-- Split the rational integrand without dividing by `p + 1`. -/
def rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReductionAtReciprocalOrders : CalculusRule :=
  reciprocalSplit rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReduction (v "b") (quad (v "b")) (v "f") (v "g")

theorem rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReductionAtReciprocalOrders_holds_real :
    rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReductionAtReciprocalOrders.HoldsForAllExponents .real :=
  split_sound InterpretationLaws.real (v "b") (quad (v "b")) true (Or.inl ⟨rfl, rfl⟩)

theorem rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReductionAtReciprocalOrders_holds_complex :
    rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReductionAtReciprocalOrders.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| split_sound InterpretationLaws.complex (v "b") (quad (v "b")) true (Or.inl ⟨rfl, rfl⟩)

/-- Split the rational integrand without dividing by `p + 1`. -/
def rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtReciprocalOrders : CalculusRule :=
  reciprocalSplit rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction (i 0) (add (v "a") (mul (v "c") (sq (v "x")))) (v "f") (v "g")

theorem rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtReciprocalOrders_holds_real :
    rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtReciprocalOrders.HoldsForAllExponents .real :=
  split_sound InterpretationLaws.real (i 0) (add (v "a") (mul (v "c") (sq (v "x")))) true (Or.inr ⟨rfl, rfl⟩)

theorem rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtReciprocalOrders_holds_complex :
    rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtReciprocalOrders.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| split_sound InterpretationLaws.complex (i 0) (add (v "a") (mul (v "c") (sq (v "x")))) true (Or.inr ⟨rfl, rfl⟩)

/-- The regular and reciprocal-order formulas cover the written tests. -/
theorem rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm [] [rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtReciprocalOrders, rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, sample false, (0 : ℝ), by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · read_coverage [rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm, sample] at ⊢
    · filter_upwards [sample_near_real 3 2 2 (by norm_num) (by norm_num)] with t h
      have hD := h.1
      have hQ := h.2
      have hd := hD.ne'
      have hq := hQ.ne'
      read_coverage [rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm, sample, hD, hQ, hd, hq] at ⊢
  · intro E _ env t ht
    obtain ⟨hc, hx⟩ := ht
    have h := hc
    read_coverage [rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm] at h
    by_cases hp : env "p" = -1
    · refine ⟨_, List.mem_cons_self, ?_, ?_⟩
      · have hm : env "m" = -1 := by
          have balance : env "m" + 2 * env "p" + 3 = 0 := by tauto
          linear_combination balance - 2 * hp
        read_coverage [rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtReciprocalOrders, reciprocalSplit, tests, resultant, sub, AffineQuadraticReciprocals.sq, hp, hm] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, ?_⟩
      · have hn : env "p" + 1 ≠ 0 := by intro hz; apply hp; linear_combination hz
        read_coverage [rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, hn] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx

/-- The regular and reciprocal-order formulas cover the written tests. -/
theorem rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm [] [rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtReciprocalOrders, rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, sample false, (0 : ℂ), by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · read_coverage [rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm, sample] at ⊢
    · filter_upwards [sample_near_complex 3 2 2 (by norm_num) (by norm_num)] with t h
      have hD := h.1
      have hQ := h.2
      have hd := Complex.slitPlane_ne_zero hD
      have hq := Complex.slitPlane_ne_zero hQ
      read_coverage [rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm, sample, hD, hQ, hd, hq] at ⊢
  · intro E _ env t ht
    obtain ⟨hc, hx⟩ := ht
    have h := hc
    read_coverage [rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm] at h
    by_cases hp : env "p" = -1
    · refine ⟨_, List.mem_cons_self, ?_, ?_⟩
      · have hm : env "m" = -1 := by
          have balance : env "m" + 2 * env "p" + 3 = 0 := by tauto
          linear_combination balance - 2 * hp
        read_coverage [rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtReciprocalOrders, reciprocalSplit, tests, resultant, sub, AffineQuadraticReciprocals.sq, hp, hm] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, ?_⟩
      · have hn : env "p" + 1 ≠ 0 := by intro hz; apply hp; linear_combination hz
        read_coverage [rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, hn] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx

/-- The regular and reciprocal-order formulas cover the written tests. -/
theorem rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm [] [rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtReciprocalOrders, rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, sample true, (0 : ℝ), by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · read_coverage [rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, sample] at ⊢
    · filter_upwards [sample_near_real 2 0 1 (by norm_num) (by norm_num)] with t h
      have hD := h.1
      have hQ := h.2
      simp only [zero_mul, add_zero] at hQ
      have hd := hD.ne'
      have hq := hQ.ne'
      read_coverage [rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, sample, hD, hQ, hd, hq] at ⊢
  · intro E _ env t ht
    obtain ⟨hc, hx⟩ := ht
    have h := hc
    read_coverage [rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm] at h
    by_cases hp : env "p" = -1
    · refine ⟨_, List.mem_cons_self, ?_, ?_⟩
      · have hm : env "m" = -1 := by
          have balance : env "m" + 2 * env "p" + 3 = 0 := by tauto
          linear_combination balance - 2 * hp
        read_coverage [rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtReciprocalOrders, reciprocalSplit, tests, resultant, sub, AffineQuadraticReciprocals.sq, hp, hm] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, ?_⟩
      · have hn : env "p" + 1 ≠ 0 := by intro hz; apply hp; linear_combination hz
        read_coverage [rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, hn] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx

/-- The regular and reciprocal-order formulas cover the written tests. -/
theorem rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm [] [rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtReciprocalOrders, rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, sample true, (0 : ℂ), by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · read_coverage [rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, sample] at ⊢
    · filter_upwards [sample_near_complex 2 0 1 (by norm_num) (by norm_num)] with t h
      have hD := h.1
      have hQ := h.2
      simp only [zero_mul, add_zero] at hQ
      have hd := Complex.slitPlane_ne_zero hD
      have hq := Complex.slitPlane_ne_zero hQ
      read_coverage [rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, sample, hD, hQ, hd, hq] at ⊢
  · intro E _ env t ht
    obtain ⟨hc, hx⟩ := ht
    have h := hc
    read_coverage [rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm] at h
    by_cases hp : env "p" = -1
    · refine ⟨_, List.mem_cons_self, ?_, ?_⟩
      · have hm : env "m" = -1 := by
          have balance : env "m" + 2 * env "p" + 3 = 0 := by tauto
          linear_combination balance - 2 * hp
        read_coverage [rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtReciprocalOrders, reciprocalSplit, tests, resultant, sub, AffineQuadraticReciprocals.sq, hp, hm] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, ?_⟩
      · have hn : env "p" + 1 ≠ 0 := by intro hz; apply hp; linear_combination hz
        read_coverage [rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, hn] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx

/-- The regular and reciprocal-order formulas cover the written tests. -/
theorem rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReduction_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReduction [] [rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReductionAtReciprocalOrders, rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, sample false, (0 : ℝ), by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · read_coverage [rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReduction, sample] at ⊢
    · filter_upwards [sample_near_real 3 2 2 (by norm_num) (by norm_num)] with t h
      have hD := h.1
      have hQ := h.2
      have hd := hD.ne'
      have hq := hQ.ne'
      read_coverage [rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReduction, sample, hD, hQ, hd, hq] at ⊢
  · intro E _ env t ht
    obtain ⟨hc, hx⟩ := ht
    have h := hc
    read_coverage [rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReduction] at h
    by_cases hp : env "p" = -1
    · refine ⟨_, List.mem_cons_self, ?_, ?_⟩
      · have hm : env "m" = -1 := by
          have balance : env "m" + 2 * env "p" + 3 = 0 := by tauto
          linear_combination balance - 2 * hp
        read_coverage [rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReductionAtReciprocalOrders, reciprocalSplit, tests, resultant, sub, AffineQuadraticReciprocals.sq, hp, hm] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, ?_⟩
      · have hn : env "p" + 1 ≠ 0 := by intro hz; apply hp; linear_combination hz
        read_coverage [rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, hn] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx

/-- The regular and reciprocal-order formulas cover the written tests. -/
theorem rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReduction_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReduction [] [rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReductionAtReciprocalOrders, rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, sample false, (0 : ℂ), by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · read_coverage [rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReduction, sample] at ⊢
    · filter_upwards [sample_near_complex 3 2 2 (by norm_num) (by norm_num)] with t h
      have hD := h.1
      have hQ := h.2
      have hd := Complex.slitPlane_ne_zero hD
      have hq := Complex.slitPlane_ne_zero hQ
      read_coverage [rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReduction, sample, hD, hQ, hd, hq] at ⊢
  · intro E _ env t ht
    obtain ⟨hc, hx⟩ := ht
    have h := hc
    read_coverage [rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReduction] at h
    by_cases hp : env "p" = -1
    · refine ⟨_, List.mem_cons_self, ?_, ?_⟩
      · have hm : env "m" = -1 := by
          have balance : env "m" + 2 * env "p" + 3 = 0 := by tauto
          linear_combination balance - 2 * hp
        read_coverage [rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReductionAtReciprocalOrders, reciprocalSplit, tests, resultant, sub, AffineQuadraticReciprocals.sq, hp, hm] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, ?_⟩
      · have hn : env "p" + 1 ≠ 0 := by intro hz; apply hp; linear_combination hz
        read_coverage [rubi01_02_01_03Version4_16Rule044LinearPowerTimesLinearTimesQuadraticPowerReductionNondegenerate, hn] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx

/-- The regular and reciprocal-order formulas cover the written tests. -/
theorem rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction [] [rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtReciprocalOrders, rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, sample true, (0 : ℝ), by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · read_coverage [rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, sample] at ⊢
    · filter_upwards [sample_near_real 2 0 1 (by norm_num) (by norm_num)] with t h
      have hD := h.1
      have hQ := h.2
      simp only [zero_mul, add_zero] at hQ
      have hd := hD.ne'
      have hq := hQ.ne'
      read_coverage [rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, sample, hD, hQ, hd, hq] at ⊢
  · intro E _ env t ht
    obtain ⟨hc, hx⟩ := ht
    have h := hc
    read_coverage [rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction] at h
    by_cases hp : env "p" = -1
    · refine ⟨_, List.mem_cons_self, ?_, ?_⟩
      · have hm : env "m" = -1 := by
          have balance : env "m" + 2 * env "p" + 3 = 0 := by tauto
          linear_combination balance - 2 * hp
        read_coverage [rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtReciprocalOrders, reciprocalSplit, tests, resultant, sub, AffineQuadraticReciprocals.sq, hp, hm] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, ?_⟩
      · have hn : env "p" + 1 ≠ 0 := by intro hz; apply hp; linear_combination hz
        read_coverage [rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, hn] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx

/-- The regular and reciprocal-order formulas cover the written tests. -/
theorem rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction [] [rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtReciprocalOrders, rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, sample true, (0 : ℂ), by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · read_coverage [rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, sample] at ⊢
    · filter_upwards [sample_near_complex 2 0 1 (by norm_num) (by norm_num)] with t h
      have hD := h.1
      have hQ := h.2
      simp only [zero_mul, add_zero] at hQ
      have hd := Complex.slitPlane_ne_zero hD
      have hq := Complex.slitPlane_ne_zero hQ
      read_coverage [rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, sample, hD, hQ, hd, hq] at ⊢
  · intro E _ env t ht
    obtain ⟨hc, hx⟩ := ht
    have h := hc
    read_coverage [rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction] at h
    by_cases hp : env "p" = -1
    · refine ⟨_, List.mem_cons_self, ?_, ?_⟩
      · have hm : env "m" = -1 := by
          have balance : env "m" + 2 * env "p" + 3 = 0 := by tauto
          linear_combination balance - 2 * hp
        read_coverage [rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtReciprocalOrders, reciprocalSplit, tests, resultant, sub, AffineQuadraticReciprocals.sq, hp, hm] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, ?_⟩
      · have hn : env "p" + 1 ≠ 0 := by intro hz; apply hp; linear_combination hz
        read_coverage [rubi01_02_01_03Version4_16Rule045LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, hn] at ⊢
        ring_nf at h ⊢
        tauto
      · exact hx

end OSR.Rubi
