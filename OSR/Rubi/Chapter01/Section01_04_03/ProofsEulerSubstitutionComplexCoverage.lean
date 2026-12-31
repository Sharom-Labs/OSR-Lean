module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerSubstitutionByComplexParts
public import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerSubstitutionRealCoverage
import OSR.Toolkit.RepeatedEulerWitness

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "source" => rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted
local notation "stationary" => rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAtConstantSource
local notation "folded" => rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldPartsOffComplexCut
local notation "ordinary" => rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Function.update,
    evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complexWithHeads,
    Complex.cpow_natCast])

private theorem euler_complex_partition (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).CoversAt source [stationary, folded, ordinary] := by
  intro env t h
  let a := env "a"; let b := env "b"; let c := env "c"
  let e := env "e"; let f := env "f"
  have hE : e^2 = c*f^2 := by
    have hh := (h.1 _ (List.mem_cons_self ..)).2.2
    simp [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, e, c, f, Complex.cpow_natCast] at hh ⊢
    linear_combination hh
  have hbal : (CoverageReading.complex E).condition env eulerFoldBalance := by
    simp [CoverageReading.complex, eulerFoldBalance, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed,
      e, c, f, Complex.cpow_natCast, intValue?_eq_some_iff] at hE ⊢
    exact ⟨.inl ⟨2, rfl, by norm_num⟩, .inl ⟨2, rfl, by norm_num⟩, hE⟩
  have hs (he : e = 0) (hh : f = 0 ∨ b = 0 ∧ c = 0) :
      (CoverageReading.complex E).AppliesAt stationary env t := by
    refine ⟨?_, h.2⟩
    intro k hk
    simp only [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAtConstantSource,
      List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hh with hf | ⟨hb, hc⟩ <;> rcases hk with rfl | rfl | rfl <;>
      simp [CoverageReading.complex, eulerZero, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        evalWithPowers, e, f, b, c, *]
  by_cases hf : f = 0
  · have he : e = 0 := by simpa [hf] using hE
    exact ⟨stationary, by simp, hs he (.inl hf)⟩
  by_cases hD : b^2 - 4*a*c = 0
  · by_cases hc : c = 0
    · have he : e = 0 := by simpa [hc] using hE
      have hb : b = 0 := by simpa [hc] using hD
      exact ⟨stationary, by simp, hs he (.inr ⟨hb, hc⟩)⟩
    have he : e ≠ 0 := fun he => (mul_ne_zero hc (pow_ne_zero 2 hf)) (by simpa [he] using hE.symm)
    refine ⟨folded, by simp, ?_, h.2⟩
    intro k hk
    simp only [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldPartsOffComplexCut,
      eulerComplexPartsConditions, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · simp [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
        PowerExtension.complexWithHeads, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed,
        a, b, c, Complex.cpow_natCast, intValue?_eq_some_iff] at hD ⊢
      exact ⟨.inl ⟨2, rfl, by norm_num⟩, hD⟩
    · simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, c] using hc
    · exact hbal
    · simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, e] using he
  · refine ⟨ordinary, by simp, ?_, h.2⟩
    intro k hk
    simp only [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate,
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact h.1 _ (List.mem_cons_self ..)
    · simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, f] using hf
    · simp [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed,
        a, b, c, Complex.cpow_natCast, intValue?_eq_some_iff] at hD ⊢
      exact ⟨.inl ⟨2, rfl, by norm_num⟩, fun h => hD (by linear_combination h)⟩

/-- The written complex source is covered by the stationary, repeated-root,
and ordinary Euler charts. -/
theorem rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted_covered_by_variants_complex :
    (source).CoveredByVariants [] [stationary, folded, ordinary] .complex := by
  refine ⟨by simp, ?_, ?_, fun E _ => euler_complex_partition E⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · let env : String → ℂ := fun s => if s = "b" ∨ s = "h" then 2 else if s = "d" then 3 else if s = "e" then -1 else 1
    refine ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · complex_defined [CoverageReading.complex, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted, env]
    · filter_upwards [euler_sample_complex (-1) (by norm_num)] with v ⟨hV, hQ, hY⟩
      have hY' : (3 + -v + ComplexFunctions.sqrt (1+2*v+v^2)) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (.inl (by simpa using hY))
      have hZ : 1+2*(3 + -v + ComplexFunctions.sqrt (1+2*v+v^2)) ∈ Complex.slitPlane := by
        apply Complex.mem_slitPlane_iff.mpr ∘ Or.inl
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at ⊢
        have hp : 0 < (3 + -v + ComplexFunctions.sqrt (1+2*v+v^2)).re := by simpa using hY
        simp only [Complex.add_re, Complex.neg_re, Complex.re_ofNat] at hp ⊢
        linarith
      complex_defined [CoverageReading.complex, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution, env, hV, hQ, hY', hZ]

end OSR.Rubi
