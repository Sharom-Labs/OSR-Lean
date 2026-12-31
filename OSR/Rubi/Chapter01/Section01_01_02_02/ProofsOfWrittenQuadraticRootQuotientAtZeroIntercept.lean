module

public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules001To033
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # The printed root quotient at a zero intercept

At `a=0`, the printed quotient is locally constant on a regular chart and
maps straight to a zero of the residual denominator.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

namespace WrittenQuadraticRootQuotient

abbrev v := Expr.var
abbrev s := Expr.app2 .add (v "p") (.app2 .mul (.app2 .add (v "m") (.int 1)) (.pow (.int 2) (.int (-1))))
abbrev tests : List Condition := [.int s, .gt (v "p") (.int (-1)), .gt (.int 0) (v "p")]
abbrev denominatorBinding : Condition := .eq (.fn "k" (.args [v "p"])) (.head ⟨"rubi1", "Denominator"⟩ (.args [v "p"]))

def sample {K : Type} [Field K] (n : String) : K :=
  if n = "a" then 0 else if n = "m" then 2 else if n = "p" then -1/2 else 1

def withFunctionsEqualTwo {K : Type} [OfNat K 2] (E : HeadInterpretation K) : HeadInterpretation K :=
  {E with fn := fun _ _ => 2, fnDefined := fun _ _ => True}

theorem admits_withFunctionsEqualTwo {K : Type} [OfNat K 2] {E : HeadInterpretation K}
    {sel : HeadSemantics → Option (HeadMeaning K)} {hs : List HeadSemantics} (h : E.Admits sel hs) :
    (withFunctionsEqualTwo E).Admits sel hs := h

end WrittenQuadraticRootQuotient

open WrittenQuadraticRootQuotient

/-- The printed order tests and the binding of its local denominator `k`. -/
def rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted : CalculusRule :=
  { rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution with
    id := rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution.id ++ "AsPrinted"
    conditions := denominatorBinding :: tests
    offCutReal := []
    offCutComplex := [] }

noncomputable def rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.heads : List HeadSemantics := [Heads.denominator]

/-- With `a=0`, `b=1`, `m=2`, `p=-1/2` the written order is `s=1`.
The regular point `x=1` maps to `y=1`, where the written residual divides by zero. -/
theorem rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.heads rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let G := withFunctionsEqualTwo E
  have hG := admits_withFunctionsEqualTwo hE
  have D : DenominatorHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation G) :=
    hG Heads.denominator (by simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.heads]) _ rfl
  have hd := DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den
    (P := PowerExtension.realWithHeads G) D (A := sample) (m := "p") (q := -1/2) (by norm_num [sample])
  have hf : ∀ n xs, (FieldInterpretation.real.withHeadInterpretation G).ext.fn n xs = 2 := fun _ _ => rfl
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted) rfl sample 1 ?_ ?_
    rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.integrals.head! (by simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution, List.head!]) ?_ (h.2 G hG)
  · intro c hc
    simp only [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted, tests, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, hd.1, ?_⟩
      rw [hd.2]
      norm_num [evalWithPowers, hf]
    · real_defined [s, sample, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
    · real_defined [sample, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
    · real_defined [sample, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have ht : ∀ᶠ x : ℝ in 𝓝 1, 0 < x := lt_mem_nhds (by norm_num)
    filter_upwards [ht] with x hx
    real_defined [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution, sample, Function.update, PowerExtension.realWithHeads,
      FieldInterpretation.withHeadInterpretation, hx, hx.ne', sq_pos_of_pos hx]
  · real_defined [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution, hf, sample, Function.update, List.head!,
      PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Real.one_rpow]

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, Complex.one_cpow, substitutedValueAtWithPowers,
    List.lookup, List.head!])

/-- The same regular-source witness maps to a zero residual base over ℂ. -/
theorem rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.heads rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let G := withFunctionsEqualTwo E
  have hG := admits_withFunctionsEqualTwo hE
  have D : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation G) :=
    hG Heads.denominator (by simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.heads]) _ rfl
  have hd := DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den
    (P := PowerExtension.complexWithHeads G) D (A := sample) (m := "p") (q := -1/2) (by norm_num [sample])
  have hf : ∀ n xs, (FieldInterpretation.complex.withHeadInterpretation G).ext.fn n xs = 2 := fun _ _ => rfl
  let I := FieldInterpretation.complex.withHeadInterpretation G
  let P := PowerExtension.complexWithHeads G
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted)
    (I := I) (P := P) (D := HasValueOffCuts I P .complex rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.varyingVariables)
    (C := ConditionHoldsWithPrincipalValues I P .complex) rfl (sample : String → ℂ) 1 ?_ ?_
    rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.integrals.head! (by simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution, List.head!]) ?_ ?_
  · intro c hc
    simp only [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted, tests, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, hd.1, ?_⟩
      rw [hd.2]
      norm_num [evalWithPowers, I, hf]
    · complex_defined [I, P, s, sample, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    · complex_defined [I, P, sample, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    · complex_defined [I, P, sample, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · have ht : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane ∧ x^2 ∈ Complex.slitPlane := by
      have h1 : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
      have h2 : ContinuousAt (fun x : ℂ => x ^ 2) 1 := by fun_prop
      exact h1.and (h2.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp)))

    filter_upwards [ht] with x hx
    complex_defined [I, P, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution, sample, Function.update, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, hx.1, hx.2, Complex.slitPlane_ne_zero hx.1, Complex.slitPlane_ne_zero hx.2]
  · complex_defined [I, P, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution, hf, sample, Function.update,
      PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation, Complex.mem_slitPlane_iff]
  · simpa only [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution, undefinedOnBranchCutsOf, undefinedAtZerosOf] using (h.2 G hG).2.2

open BinomialOrderSplitting

/-- Split the powered quadratic into two residuals, without selecting a root or
requiring `p` to have a denominator. The source and printed tests are unchanged. -/
def rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionByBinomialOrderSplitting : CalculusRule :=
  splitOrder { rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution with shape := .antiderivRec, substs := [], conditions := tests }
    (.right (.pow (v "x") (v "m")) .factor) "a" "b" (.pow (v "x") (.int 2)) (v "p")

def rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionByBinomialOrderSplitting_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionByBinomialOrderSplitting.heads rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionByBinomialOrderSplitting .real :=
  splitOrder_holds_real (by decide) (by decide) (by decide) (by decide) rfl (by decide)

theorem rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionByBinomialOrderSplitting_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionByBinomialOrderSplitting.heads rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionByBinomialOrderSplitting .complex :=
  splitOrder_holds_complex (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)

/-- The split covers the written source without new parameter or branch tests. -/
theorem rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.heads [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionByBinomialOrderSplitting] .real := by
  have hm : AllHeadsHaveMeaning HeadSemantics.real rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.heads := by
    simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.heads, Heads.denominator]
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hm
  let G := withFunctionsEqualTwo E
  have hG := admits_withFunctionsEqualTwo hE
  have D : DenominatorHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation G) :=
    hG Heads.denominator (by simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.heads]) _ rfl
  have hd := DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den
    (P := PowerExtension.realWithHeads G) D (A := sample) (m := "p") (q := -1/2) (by norm_num [sample])
  have hf : ∀ n xs, (FieldInterpretation.real.withHeadInterpretation G).ext.fn n xs = 2 := fun _ _ => rfl
  refine ⟨by simp, ?_, ⟨G, sample, 1, hG, ?_, ?_⟩, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    intro c hc
    simp only [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted, tests, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, hd.1, ?_⟩
      rw [hd.2]
      norm_num [evalWithPowers, hf]
    · real_defined [s, sample, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
    · real_defined [sample, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
    · real_defined [sample, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have ht : ∀ᶠ x : ℝ in 𝓝 1, 0 < x := lt_mem_nhds (by norm_num)
    simp only [CoverageReading.real]

    filter_upwards [ht] with x hx
    real_defined [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution, sample, Function.update, PowerExtension.realWithHeads,
      FieldInterpretation.withHeadInterpretation, hx, hx.ne', sq_pos_of_pos hx]
  · intro E _ env t h
    refine ⟨_, List.mem_singleton_self _, ?_, h.2⟩
    intro c hc
    exact h.1 c (List.mem_cons_of_mem _ hc)

/-- The split covers the written source without new parameter or branch tests. -/
theorem rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.heads [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionByBinomialOrderSplitting] .complex := by
  have hm : AllHeadsHaveMeaning HeadSemantics.complex rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.heads := by
    simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.heads, Heads.denominator]
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hm
  let G := withFunctionsEqualTwo E
  have hG := admits_withFunctionsEqualTwo hE
  have D : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation G) :=
    hG Heads.denominator (by simp [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted.heads]) _ rfl
  have hd := DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den
    (P := PowerExtension.complexWithHeads G) D (A := sample) (m := "p") (q := -1/2) (by norm_num [sample])
  have hf : ∀ n xs, (FieldInterpretation.complex.withHeadInterpretation G).ext.fn n xs = 2 := fun _ _ => rfl
  let I := FieldInterpretation.complex.withHeadInterpretation G
  let P := PowerExtension.complexWithHeads G
  refine ⟨by simp, ?_, ⟨G, sample, 1, hG, ?_, ?_⟩, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.complex]
    intro c hc
    simp only [rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted, tests, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, hd.1, ?_⟩
      rw [hd.2]
      norm_num [evalWithPowers, I, hf]
    · complex_defined [I, P, s, sample, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    · complex_defined [I, P, sample, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    · complex_defined [I, P, sample, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · simp only [CoverageReading.complex]
    have ht : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane ∧ x^2 ∈ Complex.slitPlane := by
      have h1 : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
      have h2 : ContinuousAt (fun x : ℂ => x ^ 2) 1 := by fun_prop
      exact h1.and (h2.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp)))

    filter_upwards [ht] with x hx
    complex_defined [I, P, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitutionAsPrinted, rubi01_01_02_02Rule033XPowerTimesQuadraticBinomialPowerSubstitution, sample, Function.update, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, hx.1, hx.2, Complex.slitPlane_ne_zero hx.1, Complex.slitPlane_ne_zero hx.2]
  · intro E _ env t h
    refine ⟨_, List.mem_singleton_self _, ?_, h.2⟩
    intro c hc
    exact h.1 c (List.mem_cons_of_mem _ hc)

end OSR.Rubi
