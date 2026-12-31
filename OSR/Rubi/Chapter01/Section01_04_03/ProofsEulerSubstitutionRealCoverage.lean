module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerSubstitutionAtConstantSource
public import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerSubstitutionByFoldParts
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerShift
import OSR.Toolkit.RepeatedEulerWitness

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local notation "source" => rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted
local notation "stationary" => rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAtConstantSource
local notation "folded" => rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts
/-- Reuse the nondegenerate Euler proof for the versioned copy. -/
def rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate : CalculusRule :=
  { rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution with
    id := "integration.rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate"
    legacyId := (source).legacyId }

theorem rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate_holds_real :
    rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate.HoldsForAllExponents .real :=
  rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution_holds_real

theorem rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate_holds_complex :
    rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate.HoldsForAllExponents .complex :=
  rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution_holds_complex

local notation "ordinary" => rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate

private theorem euler_c_pos_if_repeated_source {a b c t : ℝ} (hc : c ≠ 0)
    (hD : b^2 - 4*a*c = 0) (hQ : ∀ᶠ v in 𝓝 t, 0 ≤ a+b*v+c*v^2) : 0 < c := by
  let z := -b / (2*c)
  have hf (v : ℝ) : a+b*v+c*v^2 = c*(v-z)^2 := by
    dsimp [z]; field_simp [hc]; linear_combination -hD
  have hp : ∃ v : ℝ, v ≠ z ∧ 0 ≤ a+b*v+c*v^2 := by
    rcases eq_or_ne t z with rfl | ht
    · obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff.mp hQ
      refine ⟨z + ε/2, by linarith, hB ?_⟩
      rw [Real.dist_eq, show z + ε/2 - z = ε/2 by ring, abs_of_pos (by positivity)]
      linarith
    · exact ⟨t, ht, hQ.self_of_nhds⟩
  obtain ⟨v, hv, h⟩ := hp
  rw [hf] at h
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left h (sq_pos_of_ne_zero (sub_ne_zero.mpr hv))) hc.symm

private theorem euler_real_partition (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).CoversAt source [stationary, folded, ordinary] := by
  intro env t h
  let a := env "a"; let b := env "b"; let c := env "c"
  let e := env "e"; let f := env "f"
  have hE : e^2 = c*f^2 := by
    have hh := (h.1 _ (List.mem_cons_self ..)).2.2
    simp [evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, e, c, f, Real.rpow_natCast] at hh ⊢
    linarith
  have hbal : (CoverageReading.real E).condition env eulerFoldBalance := by
    simp [CoverageReading.real, eulerFoldBalance, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, e, c, f, Real.rpow_natCast, intValue?_eq_some_iff] at hE ⊢
    exact ⟨.inl ⟨2, rfl, by norm_num⟩, .inl ⟨2, rfl, by norm_num⟩, hE⟩
  have hs (he : e = 0) (hh : f = 0 ∨ b = 0 ∧ c = 0) :
      (CoverageReading.real E).AppliesAt stationary env t := by
    refine ⟨?_, h.2⟩
    intro k hk
    simp only [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAtConstantSource,
      List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hh with hf | ⟨hb, hc⟩ <;> rcases hk with rfl | rfl | rfl <;>
      simp [CoverageReading.real, eulerZero, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, e, f, b, c, *]
  by_cases hf : f = 0
  · have he : e = 0 := by simpa [hf] using hE
    exact ⟨stationary, by simp, hs he (.inl hf)⟩
  by_cases hD : b^2 - 4*a*c = 0
  · by_cases hc : c = 0
    · have he : e = 0 := by simpa [hc] using hE
      have hb : b = 0 := by simpa [hc] using hD
      exact ⟨stationary, by simp, hs he (.inr ⟨hb, hc⟩)⟩
    have hQ : ∀ᶠ v in 𝓝 t, 0 ≤ a+b*v+c*v^2 := by
      filter_upwards [h.2] with v hv
      simp [CoverageReading.real, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution,
        DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, a, b, c,
        Real.rpow_natCast, intValue?_eq_some_iff] at hv
      exact hv.1.1.2
    have hc' := euler_c_pos_if_repeated_source hc hD hQ
    have he : e ≠ 0 := fun he => (mul_ne_zero hc (pow_ne_zero 2 hf)) (by simpa [he] using hE.symm)
    refine ⟨folded, by simp, ?_, h.2⟩
    intro k hk
    simp only [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts,
      eulerFoldPartsConditions, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        PowerExtension.realWithHeads, a, b, c, Real.rpow_natCast, intValue?_eq_some_iff] at hD ⊢
      exact ⟨.inl ⟨2, rfl, by norm_num⟩, hD⟩
    · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, c] using hc'
    · exact hbal
    · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, e] using he
  · refine ⟨ordinary, by simp, ?_, h.2⟩
    intro k hk
    simp only [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate,
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact h.1 _ (List.mem_cons_self ..)
    · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, f] using hf
    · simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        a, b, c, Real.rpow_natCast, intValue?_eq_some_iff] at hD ⊢
      exact ⟨.inl ⟨2, rfl, by norm_num⟩, fun h => hD (by linarith)⟩

/-- The written real source is covered by the stationary, repeated-root,
and ordinary Euler charts, without excluding points at a defined fold. -/
theorem rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted_covered_by_variants_real :
    (source).CoveredByVariants [] [stationary, folded, ordinary] .real := by
  refine ⟨by simp, ?_, ?_, fun E _ => euler_real_partition E⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · let env : String → ℝ := fun s => if s = "b" ∨ s = "h" then 2 else if s = "d" then 3 else if s = "e" then -1 else 1
    refine ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · real_defined [CoverageReading.real, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        env, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff]
    · filter_upwards [euler_sample_real (-1) (by norm_num)] with v ⟨hV, hQ, hY⟩
      have hY' : 0 < 3 + -v + Real.sqrt (1 + 2*v + v^2) := by simpa using hY
      have hZ : 0 < 1 + 2*(3 + -v + Real.sqrt (1 + 2*v + v^2)) := by linarith
      real_defined [CoverageReading.real, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution, env, Function.update,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        intValue?_eq_some_iff, hV, hQ, hY', hZ]

end OSR.Rubi
