module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerWeightedAffineRoot
public import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerWeightedStationary
public import OSR.Toolkit.VariantCoverage
import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerShift
import OSR.Toolkit.RepeatedEulerWitness

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "written" => rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted
/-- Use the existing nondegenerate proof for this version of the written rule. -/
def rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate : CalculusRule :=
  { rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution with
    id := "integration.rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate"
    legacyId := (written).legacyId }

theorem rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate_holds_real :
    rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate.HoldsForAllExponents .real :=
  rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution_holds_real

theorem rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate_holds_complex :
    rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate.HoldsForAllExponents .complex :=
  rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution_holds_complex

local notation "ordinary" => rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate
local notation "affineRoot" => rubi01_04_03Rule021EulerWeightedAffineRoot
local notation "constantChart" => rubi01_04_03Rule021EulerWeightedConstant
local notation "affinePower" => rubi01_04_03Rule021EulerWeightedStationaryAffinePower
local notation "affineLog" => rubi01_04_03Rule021EulerWeightedStationaryAffineLog
local notation "repeatedLog" => rubi01_04_03Rule021EulerWeightedStationaryRepeatedLog

abbrev eulerWeightedRealCharts : List CalculusRule := [ordinary, affineRoot,
  rubi01_04_03Rule021EulerWeightedPowerParts, rubi01_04_03Rule021EulerWeightedLogParts,
  constantChart, affinePower, affineLog, rubi01_04_03Rule021EulerWeightedStationaryLower,
  rubi01_04_03Rule021EulerWeightedStationaryRaise, repeatedLog]

/-- The quadratic weight splits into constant, affine, and quadratic orders. -/
theorem euler_weighted_stationary_chart {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    (g h i m : 𝕜) : (h = 0 ∧ i = 0) ∨
      (i = 0 ∧ (h*(m+1) ≠ 0 ∨ h ≠ 0 ∧ m = -1)) ∨
      (2*i*(2*m+1) ≠ 0) ∨ ((m+1)*(4*i*g-h^2) ≠ 0) ∨
      (i ≠ 0 ∧ 4*i*g-h^2 = 0 ∧ 2*m+1 = 0) := by
  by_cases hi : i = 0
  · by_cases hh : h = 0
    · exact .inl ⟨hh,hi⟩
    · refine .inr (.inl ⟨hi, ?_⟩)
      by_cases hm : m+1 = 0
      · exact .inr ⟨hh, eq_neg_of_add_eq_zero_left hm⟩
      · exact .inl (mul_ne_zero hh hm)
  · right; right
    by_cases hm : 2*m+1 = 0
    · right
      by_cases hD : 4*i*g-h^2 = 0
      · exact .inr ⟨hi,hD,hm⟩
      · exact .inl (mul_ne_zero (fun hz => by rw [eq_neg_of_add_eq_zero_left hz] at hm; norm_num at hm) hD)
    · exact .inl (mul_ne_zero (mul_ne_zero two_ne_zero hi) hm)

set_option hygiene false in
local macro "real_guards" : tactic =>
  `(tactic| norm_num [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, eulerZero, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, Real.rpow_natCast, intValue?_eq_some_iff, Expr.closed, ewsD, foldDisc,
    ← (show a = env "a" from rfl), ← (show b = env "b" from rfl), ← (show c = env "c" from rfl),
    ← (show e = env "e" from rfl), ← (show f = env "f" from rfl), ← (show g = env "g" from rfl),
    ← (show h = env "h" from rfl), ← (show i = env "i" from rfl), ← (show m = env "m" from rfl), *] <;>
    first | assumption | tauto | positivity)

private theorem euler_weighted_real_partition (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).CoversAt written eulerWeightedRealCharts := by
  intro env t src
  let a := env "a"; let b := env "b"; let c := env "c"
  let e := env "e"; let f := env "f"; let g := env "g"
  let h := env "h"; let i := env "i"; let m := env "m"
  have hE' := (src.1 _ (List.mem_cons_self ..)).2.2
  have hh' := (src.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2.2
  have hE : e^2 = c*f^2 := by
    simp [evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, Real.rpow_natCast, e,c,f] at hE' ⊢
    linarith
  have hh : c*h = b*i := by
    simp [evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, c,h,b,i] at hh' ⊢
    linarith
  have steady (he : e = 0) (hs : f = 0 ∨ b = 0 ∧ c = 0) :
      ∀ k ∈ ewsConditions, (CoverageReading.real E).condition env k := by
    intro k hk
    simp only [ewsConditions, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hs with hf | ⟨hb,hc⟩ <;> rcases hk with rfl | rfl | rfl <;> real_guards
  have stationary (he : e = 0) (hs : f = 0 ∨ b = 0 ∧ c = 0) :
      ∃ v ∈ eulerWeightedRealCharts, (CoverageReading.real E).AppliesAt v env t := by
    have aux (keys : List Condition) (hk : ∀ k ∈ keys, (CoverageReading.real E).condition env k) :
        ∀ k ∈ ewsConditions ++ keys, (CoverageReading.real E).condition env k := by
      intro k hx
      exact (List.mem_append.1 hx).elim (steady he hs k) (hk k)
    rcases euler_weighted_stationary_chart g h i m with ⟨hh,hi⟩ | ⟨hi,ha | ⟨hh,hm⟩⟩ | hl | hr | ⟨hi,hD,hm⟩
    · refine ⟨constantChart, by simp [eulerWeightedRealCharts], aux _ ?_, src.2⟩
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> real_guards
    · refine ⟨affinePower, by simp [eulerWeightedRealCharts], aux _ ?_, src.2⟩
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> real_guards
    · refine ⟨affineLog, by simp [eulerWeightedRealCharts], aux _ ?_, src.2⟩
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> real_guards
    · refine ⟨rubi01_04_03Rule021EulerWeightedStationaryLower, by simp [eulerWeightedRealCharts], aux _ ?_, src.2⟩
      intro k hk
      obtain rfl := List.mem_singleton.mp hk
      real_guards
    · refine ⟨rubi01_04_03Rule021EulerWeightedStationaryRaise, by simp [eulerWeightedRealCharts], aux _ ?_, src.2⟩
      intro k hk
      obtain rfl := List.mem_singleton.mp hk
      real_guards
    · refine ⟨repeatedLog, by simp [eulerWeightedRealCharts], aux _ ?_, src.2⟩
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> real_guards
  by_cases hf : f = 0
  · exact stationary (by simpa [hf] using hE) (.inl hf)
  by_cases hc : c = 0
  · have he : e = 0 := by simpa [hc] using hE
    by_cases hb : b = 0
    · exact stationary he (.inr ⟨hb,hc⟩)
    have hi : i = 0 := (mul_eq_zero.mp (by simpa [hc] using hh.symm)).resolve_left hb
    refine ⟨affineRoot, by simp [eulerWeightedRealCharts], ?_, src.2⟩
    intro k hk
    simp only [rubi01_04_03Rule021EulerWeightedAffineRoot, ewaConditions, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> real_guards
  by_cases hD : b^2-4*a*c = 0
  · have parts (resonant : Bool) (hm : if resonant then 2*m+1 = 0 else 2*m+1 ≠ 0) :
        (CoverageReading.real E).AppliesAt (eulerWeightedParts resonant) env t := by
      refine ⟨?_, src.2⟩
      intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact src.1 k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · real_guards
      · real_guards
      · cases resonant <;> real_guards
    by_cases hm : 2*m+1 = 0
    · exact ⟨rubi01_04_03Rule021EulerWeightedLogParts, by simp [eulerWeightedRealCharts], parts true hm⟩
    · exact ⟨rubi01_04_03Rule021EulerWeightedPowerParts, by simp [eulerWeightedRealCharts], parts false hm⟩
  · refine ⟨ordinary, by simp [eulerWeightedRealCharts], ?_, src.2⟩
    intro k hk
    have hk' : k ∈ (written).conditions ++ (ordinary).conditions.drop 5 := hk
    rcases List.mem_append.1 hk' with hk' | hk'
    · exact src.1 k hk'
    simp only [rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate,
      rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution,
      List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl | rfl
    · real_guards
    · real_guards
    · have hD' : b^2 + -4*a*c ≠ 0 := fun h => hD (by linarith)
      real_guards

/-- The real charts jointly cover the written source, including the degenerate coefficients. -/
theorem rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted_covered_by_variants_real :
    (written).CoveredByVariants []
    [ordinary, affineRoot,
  rubi01_04_03Rule021EulerWeightedPowerParts, rubi01_04_03Rule021EulerWeightedLogParts,
  constantChart, affinePower, affineLog, rubi01_04_03Rule021EulerWeightedStationaryLower,
  rubi01_04_03Rule021EulerWeightedStationaryRaise, repeatedLog] .real := by
  refine ⟨by simp [eulerWeightedRealCharts], ?_, ?_, fun E _ => euler_weighted_real_partition E⟩
  · intro v hv
    simp only [eulerWeightedRealCharts, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩
  · let env : String → ℝ := fun s => if s = "b" ∨ s = "h" then 2 else if s = "d" then 3 else if s = "e" then -1 else 1
    refine ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · norm_num [CoverageReading.real, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        env, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff,
        Real.rpow_natCast, Expr.closed]
    · filter_upwards [euler_sample_real (-1) (by norm_num)] with v ⟨hV,hQ,hY⟩
      have hy : 0 < 3 + -v + Real.sqrt (1 + 2*v + v^2) := by simpa using hY
      norm_num [CoverageReading.real, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution, env, Function.update,
        DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        PowerExtension.realWithHeads, intValue?_eq_some_iff, Real.rpow_natCast, Expr.closed, hQ.le, hQ, hy,
        neg_mul]

end OSR.Rubi
