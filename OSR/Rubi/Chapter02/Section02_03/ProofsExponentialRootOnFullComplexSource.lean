module

public import OSR.Rubi.Chapter02.Section02_03.StatedRules022To056
public import OSR.Rubi.Chapter02.Section02_03.StatedRules022To106AndUnreleasedRule107AndVersion4_16Rules004To030
public import OSR.Toolkit.VariantCoverage
import OSR.Rubi.Chapter02.Section02_03.ProofsRules022To056OfPowerOfLinearInExpAndExpBySubstitution
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.UndefinedSubstitutionResult

@[expose] public noncomputable section

/-! # The denominator index in the exponential substitution -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev expRootRule := rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution
abbrev expRootRegular := rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionNondegenerate
abbrev expRootIndex : Expr := .fn "k" (.args [.var "n"])
abbrev expRootDenominator : Expr := .head ⟨"rubi1", "Denominator"⟩ (.args [.var "n"])

/-- For a rational order keep the reduced denominator; for an irrational
order keep the unit denominator of a standalone irrational number rather
than allowing an arbitrary value of `k`. -/
def rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionWithWrittenDenominator : CalculusRule :=
  { expRootRule with
    id := expRootRule.id ++ "WithWrittenDenominator"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:92"
    conditions := expRootRule.conditions ++ [.or (.eq expRootIndex (.int 1)) (.eq expRootIndex expRootDenominator)] }

noncomputable def rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionWithWrittenDenominator.heads : List HeadSemantics :=
  rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution.heads

private theorem exp_root_written_index_ge_one (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution.heads) (env : String → ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    ConditionHoldsWithPrincipalValues I P .complex env (.or (.eq expRootIndex (.int 1)) (.eq expRootIndex expRootDenominator)) →
      ConditionHoldsWithPrincipalValues I P .complex env (.ge expRootIndex (.int 1)) := by
  dsimp only
  rintro (h | h)
  · exact ⟨h.1, trivial, Or.inr h.2.2⟩
  · have X : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) :=
      hE Heads.denominator (by simp [expRootRule, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution.heads]) _ rfl
    have hd : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env expRootDenominator := by
      simpa [expRootDenominator, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedWithPowers,
        DefinedArgumentsWithPowers] using h.2.1
    obtain ⟨q, hq⟩ := X.exists_rat_eq_of_denominator_defined hd
    have hden := X.evalWithPowers_denominator_eq_den (P := PowerExtension.complexWithHeads E) hq
    have hk : E.fn "k" [env "n"] = (q.den : ℂ) := h.2.2.trans hden.2
    refine ⟨h.1, trivial, ?_⟩
    simp only [expRootIndex, evalWithPowers, evalArgumentsWithPowers, Expr.args,
      Int.cast_one, FieldInterpretation.withHeadInterpretation]
    rw [hk]
    have hq1 : 1 ≤ q.den := q.den_pos
    rcases hq1.eq_or_lt with hden | hden
    · right
      exact_mod_cast hden.symm
    · left
      change (1 : ℂ).im = 0 ∧ ((q.den : ℂ)).im = 0 ∧ (1 : ℂ).re < ((q.den : ℂ)).re
      simpa using (show (1 : ℝ) < (q.den : ℝ) by exact_mod_cast hden)

theorem rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionWithWrittenDenominator_holds_complex :
    rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionWithWrittenDenominator.HoldsForAllExponentsWithHeads
      rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionWithWrittenDenominator.heads .complex := by
  let r := rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionWithWrittenDenominator
  have H := rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionNondegenerate_holds_complex
  refine ⟨H.1, fun E hE => ?_⟩
  have hC : ∀ env, (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c) →
      ∀ c ∈ expRootRegular.conditions, ConditionHoldsWithPrincipalValues
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c := by
    intro env hc c hm
    have h₀ := hc expRootRule.conditions[0] (by simp [r, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionWithWrittenDenominator, expRootRule, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution])
    have h₁ := hc expRootRule.conditions[1] (by simp [r, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionWithWrittenDenominator, expRootRule, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution])
    have h₂ := hc expRootRule.conditions[2] (by simp [r, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionWithWrittenDenominator, expRootRule, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution])
    have hk := exp_root_written_index_ge_one E hE env
      (hc (.or (.eq expRootIndex (.int 1)) (.eq expRootIndex expRootDenominator)) (by simp [r, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionWithWrittenDenominator]))
    simp only [expRootRegular, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionNondegenerate,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact h₂
    · exact Or.inl hk
  have H' := H.2 E hE
  refine ⟨fun hn env hc t ht => H'.1 hn env (hC env hc) t ht,
    fun env hc t ht e he => H'.2.1 env (hC env hc) t ht e he, ?_⟩
  intro env hc t ht
  exact H'.2.2 env (hC env hc) t ht

abbrev expRootRatio : Expr :=
  .app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))

/-- The release root substitution keeps the integer and interval selection
of `(m+1)/n`. Those tests do not force the affine slope to be nonzero. -/
def rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted : CalculusRule :=
  { expRootRule with
    id := expRootRule.id ++ "AsPrinted"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:92"
    conditions := [.eq expRootIndex expRootDenominator, .nint (.var "n"),
      .int (.app2 .mul (.int 2) expRootRatio), .gt expRootRatio (.int 0), .gt (.int 5) expRootRatio] }

noncomputable def rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted.heads : List HeadSemantics :=
  rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution.heads

private def expRootStationarySample (k : String) : ℂ :=
  if k ∈ ["d", "m"] then 0 else if k = "n" then 2 / 3 else if k = "F" then 2 else 1

private theorem two_thirds_not_int_cast (k : ℤ) : (2 / 3 : ℂ) ≠ k := by
  intro h
  have hk : (3 : ℂ) * (k : ℂ) = 2 := by rw [← h]; norm_num
  have hz : (3 : ℤ) * k = 2 := by exact_mod_cast hk
  omega

local macro "read_root_stationary" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, expRootStationarySample, expRootIndex, expRootDenominator, expRootRatio,
    expRootRule, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution,
    rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.closed,
    Expr.variesWith, Expr.varList, PrincipalDomain.complex, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, evalWithPowers,
    evalArgumentsWithPowers, Function.update, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Complex.cpow_neg_one, Complex.one_cpow, Complex.mem_slitPlane_iff, intValue?_eq_some_iff,
    two_thirds_not_int_cast])

private def stationary_root_reading (B : HeadInterpretation ℂ) : HeadInterpretation ℂ :=
  { B with fn := fun _ _ => 3, fnDefined := fun _ _ => True }

private theorem stationary_root_reading_admits (B : HeadInterpretation ℂ)
    (hB : B.Admits HeadSemantics.complex rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution.heads) :
    (stationary_root_reading B).Admits HeadSemantics.complex
      rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution.heads := by
  intro H hH m hm
  exact hB H hH m hm

private theorem stationary_root_source (B : HeadInterpretation ℂ)
    (hB : B.Admits HeadSemantics.complex rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution.heads) :
    (CoverageReading.complex (stationary_root_reading B)).SourceAt
      rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted expRootStationarySample 0 := by
  let r := rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted
  refine ⟨?_, ?_⟩
  · intro c hc
    have HD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation (stationary_root_reading B)) :=
      (stationary_root_reading_admits B hB) Heads.denominator (by simp [expRootRule, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution.heads]) _ rfl
    let q : ℚ := ⟨2, 3, by decide, by decide⟩
    have hq : expRootStationarySample "n" = (q : ℂ) := by
      norm_num [expRootStationarySample, q, Rat.cast_def]
    have hd := HD.evalWithPowers_denominator_eq_den (P := PowerExtension.complexWithHeads (stationary_root_reading B)) hq
    have hi : ∃ k : ℤ, (3 : ℂ) = (k : ℂ) := ⟨3, by norm_num⟩
    simp only [r, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · have heq : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation (stationary_root_reading B))
          (PowerExtension.complexWithHeads (stationary_root_reading B)) expRootStationarySample expRootDenominator = 3 := by
        exact hd.2
      refine ⟨by read_root_stationary [stationary_root_reading], ⟨⟨trivial, trivial⟩, hd.1.2⟩, ?_⟩
      rw [heq]
      read_root_stationary [stationary_root_reading]
    all_goals read_root_stationary [CoverageReading.complex, hi]
  · refine Eventually.of_forall fun z => ?_
    read_root_stationary [r, stationary_root_reading, CoverageReading.complex]

/-- `n=2/3`, `m=d=0`, `F=2`, and `a=b=c=1` match the release selector.
The source is constant and has values at zero; the written multiplier divides by `d`. -/
theorem rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted.HoldsForAllExponentsWithHeads
      rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted.heads .complex := by
  intro h
  obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E := stationary_root_reading B
  have hE := stationary_root_reading_admits B hB
  let r := rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted
  have H := (h.2 E hE).2.2
  change r.HoldsOnDomain _ _ _ _ r.body at H
  have hs := stationary_root_source B hB
  refine not_holdsOnDomain_of_substitution_result_undefined (r := r) rfl ?_
    expRootStationarySample 0 hs.1 hs.2 ?_ H
  · intro i hi
    have he : i = r.integrals[0] := List.mem_singleton.1 hi
    subst i
    rfl
  · intro Φ
    read_root_stationary [r, E, stationary_root_reading, CoverageReading.complex, assignmentWithSubstitutedIntegralValuesWithPowers,
      substitutedValueAtWithPowers]

/-- With a stationary affine base the unchanged source is constant. -/
def rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAtZeroSlope : CalculusRule :=
  { expRootRule with
    id := expRootRule.id ++ "AtZeroSlope", shape := .antideriv
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:92"
    conditions := [.eq (.var "d") (.int 0)], integrals := [], substs := []
    result := .app2 .mul (.var "x") expRootRule.body }

theorem rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAtZeroSlope_holds_complex :
    rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAtZeroSlope.HoldsForAllExponents .complex := by
  let r := rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAtZeroSlope
  change r.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex
    (HasValueOffCuts _ _ .complex r.varyingVariables) (ConditionHoldsWithPrincipalValues _ _ .complex) _
  apply holds_constant_body_primitive rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have hd := hc _ (List.mem_singleton_self _)
    have hd' : env "d" = 0 := by
      simpa [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] using hd
    simp [r, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAtZeroSlope,
      expRootRule, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution,
      evalWithPowers, Function.update, hd']
  · intro env v
    simp [r, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAtZeroSlope,
      evalWithPowers, expRootRule, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution]

/-- The stationary primitive and the nonzero-slope denominator chart are
exhaustive for the written release tests in the principal-value reading. -/
theorem rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted_covered_by_variants_complex :
    rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted.CoveredByVariants
      rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted.heads
      [rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAtZeroSlope,
       rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionWithWrittenDenominator] .complex := by
  let r := rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted
  let v := rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionWithWrittenDenominator
  let z := rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAtZeroSlope
  refine ⟨by simp, by decide, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex
      rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted.heads
      rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionNondegenerate_holds_complex.1
    exact ⟨stationary_root_reading B, expRootStationarySample, 0,
      stationary_root_reading_admits B hB, stationary_root_source B hB⟩
  · intro E hE
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "d")
    · intro env t h hd
      refine ⟨?_, ?_⟩
      · intro c hc
        obtain rfl := List.mem_singleton.1 hc
        simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
          evalWithPowers] using hd
      · filter_upwards [h.2] with x hx
        simpa [CoverageReading.complex, r, z,
          rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted,
          rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAtZeroSlope,
          expRootRule, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution,
          CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, undefinedAtZerosOf,
          undefinedOnBranchCutsOf, HasValueOffCuts, Expr.variesWith, Expr.varList] using hx
    · intro env t h hd
      have hdEq := h.1 (.eq expRootIndex expRootDenominator) (List.mem_cons_self ..)
      have H : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) :=
        hE Heads.denominator (by simp [r, rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitutionAsPrinted.heads,
          rubi02_03Rule022LinearPowerTimesExpOfBinomialInLinearSubstitution.heads]) _ rfl
      have hden : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
          (PowerExtension.complexWithHeads E) env expRootDenominator := by
        simpa [CoverageReading.complex, expRootDenominator, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
          DefinedWithPowers, DefinedArgumentsWithPowers, Expr.args] using hdEq.2.1
      obtain ⟨q, hq⟩ := H.exists_rat_eq_of_denominator_defined hden
      have hval := H.evalWithPowers_denominator_eq_den (P := PowerExtension.complexWithHeads E) hq
      have hk : E.fn "k" [env "n"] ≠ 0 := by
        have he : E.fn "k" [env "n"] = (q.den : ℂ) := hdEq.2.2.trans hval.2
        rw [he]
        exact Nat.cast_ne_zero.2 q.den_ne_zero
      refine ⟨?_, h.2⟩
      intro c hc
      change c ∈ [.ne expRootIndex (.int 0), .or (.nrat (.var "n")) (.eq expRootIndex expRootDenominator),
        .ne (.var "d") (.int 0), .or (.eq expRootIndex (.int 1)) (.eq expRootIndex expRootDenominator)] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact ⟨hdEq.1, trivial, by simpa [CoverageReading.complex, evalWithPowers, evalArgumentsWithPowers, Expr.args,
          FieldInterpretation.withHeadInterpretation] using hk⟩
      · exact Or.inr hdEq
      · simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
          evalWithPowers] using hd
      · exact Or.inr hdEq

end OSR.Rubi
