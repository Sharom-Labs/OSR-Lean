module

public import OSR.Rubi.Chapter01.Section01_02_01_04.ProofsForQuadraticAndRadicalWithoutResultant
import OSR.Rubi.Chapter01.Section01_02_01_04.ProofsWithPrincipalValues

@[expose] public section
noncomputable section

/-! # Coverage by the denominator split and the affine coordinate -/

namespace OSR.Rubi.QuadraticAndRadicalWithoutResultant
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.QuadraticRadicalCharts Filter Topology

abbrev coverCases (form : Form) : List CalculusRule := match form with
  | .firstBinomial => [splitDenominator form]
  | .both => [splitDenominator form, affineDenominator false]
  | .secondBinomial => [splitDenominator form, affineDenominator true]

private theorem a_nonzero_of_binomial_test (E : HeadInterpretation ℂ) (env : String → ℂ)
    (h : C E env (.gt (z 0) negAC)) : env "a" ≠ 0 := by
  have hneg := h.2.2.2.2
  intro ha
  simp [negAC, a, c, v, z, mul, evalWithPowers, ha] at hneg

private theorem binomial_tests (E : HeadInterpretation ℂ) (env : String → ℂ)
    (h : C E env (.gt (z 0) negAC)) :
    ∀ s ∈ (splitDenominator .firstBinomial).conditions, C E env s := by
  intro s hs
  change s ∈ [.ne a (z 0), .defined (root₂ negAC)] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨trivial, trivial, by simpa [complexInterpretation, v, z, a, b, c, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation] using a_nonzero_of_binomial_test E env h⟩
  · norm_num [C, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      root₂, negAC, a, c, v, z, mul, Expr.variesWith, Expr.varList, evalWithPowers,
      PrincipalDomain.complex, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.closed, PowerExtension.complexWithHeads, Complex.cpow_natCast]

private theorem split_tests (E : HeadInterpretation ℂ) (env : String → ℂ) (secondBinomial : Bool)
    (hc : env "c" ≠ 0) (hΔ : env "b"^2-4*env "a"*env "c" ≠ 0) :
    ∀ s ∈ (splitDenominator (if secondBinomial then .secondBinomial else .both)).conditions, C E env s := by
  intro s hs
  have ht : s ∈ [.ne c (z 0), .ne (root₂ disc) (z 0)] := by cases secondBinomial <;> exact hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨trivial, trivial, by simpa [complexInterpretation, v, z, a, b, c, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation] using hc⟩
  · exact sqrt_disc_test E env hΔ

private theorem affine_tests (E : HeadInterpretation ℂ) (env : String → ℂ) (secondBinomial : Bool)
    (hc : env "c" = 0) (hb : env "b" ≠ 0) :
    ∀ s ∈ (affineDenominator secondBinomial).conditions, C E env s := by
  intro s hs
  simp only [affineDenominator, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨trivial, trivial, by simpa [complexInterpretation, v, z, a, b, c, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation] using hc⟩
  · exact ⟨trivial, trivial, by simpa [complexInterpretation, v, z, a, b, c, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation] using hb⟩

private theorem sourceAt_unchanged (E : HeadInterpretation ℂ) (form : Form) (env : String → ℂ) (t : ℂ)
    (h : (CoverageReading.complex E).SourceAt (asPrinted form) env t) :
    ∀ r ∈ coverCases form, ∀ᶠ u in 𝓝 t, (CoverageReading.complex E).defined r
      (Function.update env r.x u) (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body r.offCutComplex) r.excluded) := by
  cases form <;> intro r hr <;>
    simp only [coverCases, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl <;> exact h.2
  · subst r; exact h.2
  · rcases hr with rfl | rfl <;> exact h.2

private theorem general_covers_at (E : HeadInterpretation ℂ) (secondBinomial : Bool) :
    let form : Form := if secondBinomial then .secondBinomial else .both
    (CoverageReading.complex E).CoversAt (asPrinted form) (coverCases form) := by
  dsimp only
  intro env t ht
  let form : Form := if secondBinomial then .secondBinomial else .both
  have hd : .ne disc (z 0) ∈ (asPrinted form).conditions := by
    cases secondBinomial <;> simp [form, asPrinted, writtenTests]
  have hΔ := (ht.1 _ hd).2.2
  rw [disc_read] at hΔ
  simp [z, evalWithPowers] at hΔ
  rcases affine_or_quadratic hΔ with hc | ⟨hc, hb⟩
  · have hm : splitDenominator form ∈ coverCases form := by cases secondBinomial <;> simp [form, coverCases]
    exact ⟨splitDenominator form, hm, split_tests E env secondBinomial hc hΔ, sourceAt_unchanged E form env t ht _ hm⟩
  · have hm : affineDenominator secondBinomial ∈ coverCases form := by
      cases secondBinomial <;> simp [form, coverCases]
    exact ⟨affineDenominator secondBinomial, hm, affine_tests E env secondBinomial hc hb,
      sourceAt_unchanged E form env t ht _ hm⟩

/-- Coverage is by the actual denominator order. Neither chart inspects the
resultant or requires that the other quadratic has distinct roots. -/
theorem covers_at (E : HeadInterpretation ℂ) (form : Form) :
    (CoverageReading.complex E).CoversAt (asPrinted form) (coverCases form) := by
  cases form
  · exact general_covers_at E false
  · intro env t ht
    have hn := ht.1 (.gt (z 0) negAC) (by simp [asPrinted, writtenTests])
    have hm : splitDenominator .firstBinomial ∈ coverCases .firstBinomial := by simp [coverCases]
    exact ⟨splitDenominator .firstBinomial, hm, binomial_tests E env hn,
      sourceAt_unchanged E .firstBinomial env t ht _ hm⟩
  · exact general_covers_at E true

private theorem cases_preserve_source (form : Form) : ∀ r ∈ coverCases form,
    r.x = (asPrinted form).x ∧ r.body = (asPrinted form).body ∧
    r.independent = (asPrinted form).independent := by
  cases form <;> intro r hr <;> simp only [coverCases, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · subst r; exact ⟨rfl, rfl, rfl⟩
  · rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem written_covered (form : Form) :
    (asPrinted form).CoveredByVariants [] (coverCases form) .complex :=
  ⟨by cases form <;> simp [coverCases], cases_preserve_source form,
    inhabited_written form, fun E _ => covers_at E form⟩

end OSR.Rubi.QuadraticAndRadicalWithoutResultant

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit.QuadraticRadicalCharts QuadraticAndRadicalWithoutResultant

/-- The historical range with the printed resultant divisor. -/
def rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansionAsPrinted : CalculusRule :=
  { asPrinted .both with
    conditions := (asPrinted .both).conditions
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:24" }

/-- Split the original denominator without evaluating the pair's resultant. -/
def rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansionSplitDenominator : CalculusRule :=
  { splitDenominator .both with
    conditions := (splitDenominator .both).conditions
    result := (splitDenominator .both).result
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:24" }

/-- For denominator `1+x²` and radicand `2+i*x+x²`, the resultant is zero
while the source is regular near `x = 0`. -/
theorem rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansionAsPrinted.HoldsForAllExponents .complex := written_not_holds .both

theorem rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansionSplitDenominator_holds_complex :
    rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansionSplitDenominator.HoldsForAllExponents .complex := split_holds_complex .both

/-- Normalize the nonconstant affine denominator to the new coordinate. -/
def rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansionAffineDenominatorCoordinate : CalculusRule :=
  { affineDenominator false with
    conditions := (affineDenominator false).conditions
    result := (affineDenominator false).result
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:24" }

theorem rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansionAffineDenominatorCoordinate_holds_complex :
    rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansionAffineDenominatorCoordinate.HoldsForAllExponents .complex := affine_holds_complex false

theorem rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansionAsPrinted_covered_by_variants_complex :
    rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansionAsPrinted.CoveredByVariants []
      [rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansionSplitDenominator,
        rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansionAffineDenominatorCoordinate] .complex := written_covered .both

/-- The historical range with the printed resultant divisor. -/
def rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansionAsPrinted : CalculusRule :=
  { asPrinted .firstBinomial with
    conditions := (asPrinted .firstBinomial).conditions
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:25" }

/-- Split the original denominator without evaluating the pair's resultant. -/
def rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansionSplitDenominator : CalculusRule :=
  { splitDenominator .firstBinomial with
    conditions := (splitDenominator .firstBinomial).conditions
    result := (splitDenominator .firstBinomial).result
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:25" }

/-- For denominator `1+x²` and radicand `2+i*x+x²`, the resultant is zero
while the source is regular near `x = 0`. -/
theorem rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansionAsPrinted.HoldsForAllExponents .complex := written_not_holds .firstBinomial

noncomputable def rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansionSplitDenominator.heads : List HeadSemantics :=
  rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads

theorem rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansionSplitDenominator_holds_complex :
    rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansionSplitDenominator.HoldsForAllExponentsWithHeads rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansionSplitDenominator.heads .complex :=
  rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_complex

theorem rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansionAsPrinted_covered_by_variants_complex :
    rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansionAsPrinted.CoveredByVariants []
      [rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansionSplitDenominator] .complex := written_covered .firstBinomial

/-- The historical range with the printed resultant divisor. -/
def rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  { asPrinted .secondBinomial with
    conditions := (asPrinted .secondBinomial).conditions
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:26" }

/-- Split the original denominator without evaluating the pair's resultant. -/
def rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansionSplitDenominator : CalculusRule :=
  { splitDenominator .secondBinomial with
    conditions := (splitDenominator .secondBinomial).conditions
    result := (splitDenominator .secondBinomial).result
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:26" }

/-- For denominator `2+i*x+x²` and radicand `1+x²`, the resultant is zero
while the source is regular near `x = 0`. -/
theorem rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .complex := written_not_holds .secondBinomial

theorem rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansionSplitDenominator_holds_complex :
    rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansionSplitDenominator.HoldsForAllExponents .complex := split_holds_complex .secondBinomial

/-- Normalize the nonconstant affine denominator to the new coordinate. -/
def rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansionAffineDenominatorCoordinate : CalculusRule :=
  { affineDenominator true with
    conditions := (affineDenominator true).conditions
    result := (affineDenominator true).result
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:26" }

theorem rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansionAffineDenominatorCoordinate_holds_complex :
    rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansionAffineDenominatorCoordinate.HoldsForAllExponents .complex := affine_holds_complex true

theorem rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansionAsPrinted_covered_by_variants_complex :
    rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansionAsPrinted.CoveredByVariants []
      [rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansionSplitDenominator,
        rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansionAffineDenominatorCoordinate] .complex := written_covered .secondBinomial

end OSR.Rubi
