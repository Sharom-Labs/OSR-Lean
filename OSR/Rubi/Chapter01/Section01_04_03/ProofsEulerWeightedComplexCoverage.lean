module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerWeightedRealCoverage
public import OSR.Rubi.Chapter01.Section01_04_03.ProofsEulerWeightedComplexParts
import OSR.FractionalPower.WithExt
import OSR.Toolkit.RepeatedEulerWitness

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "written" => rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted
local notation "ordinary" => rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate
local notation "affineRoot" => rubi01_04_03Rule021EulerWeightedAffineRoot
local notation "constantChart" => rubi01_04_03Rule021EulerWeightedConstant
local notation "affinePower" => rubi01_04_03Rule021EulerWeightedStationaryAffinePower
local notation "positiveLog" => rubi01_04_03Rule021EulerWeightedStationaryAffinePositiveLog
local notation "negativeLog" => rubi01_04_03Rule021EulerWeightedStationaryAffineNegativeLog
local notation "repeatedLog" => rubi01_04_03Rule021EulerWeightedStationaryRepeatedLog

abbrev eulerWeightedComplexCharts : List CalculusRule := [ordinary, affineRoot,
  rubi01_04_03Rule021EulerWeightedPowerParts, rubi01_04_03Rule021EulerWeightedLogParts,
  constantChart, affinePower, positiveLog, negativeLog, rubi01_04_03Rule021EulerWeightedStationaryLower,
  rubi01_04_03Rule021EulerWeightedStationaryRaise, repeatedLog]

set_option hygiene false in
local macro "complex_guards" : tactic =>
  `(tactic| norm_num [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    PrincipalDomain.complex, Expr.variesWith, Expr.varList,
    evalWithPowers, eulerZero, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.cpow_natCast, intValue?_eq_some_iff, Expr.closed, ewsD, foldDisc,
    ← (show a = env "a" from rfl), ← (show b = env "b" from rfl), ← (show c = env "c" from rfl),
    ← (show e = env "e" from rfl), ← (show f = env "f" from rfl), ← (show g = env "g" from rfl),
    ← (show h = env "h" from rfl), ← (show i = env "i" from rfl), ← (show m = env "m" from rfl), *] <;>
    first | assumption | tauto | positivity)

private theorem euler_weighted_complex_partition (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).CoversAt written eulerWeightedComplexCharts := by
  intro env t src
  let a := env "a"; let b := env "b"; let c := env "c"
  let e := env "e"; let f := env "f"; let g := env "g"
  let h := env "h"; let i := env "i"; let m := env "m"
  have hE' := (src.1 _ (List.mem_cons_self ..)).2.2
  have hh' := (src.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2.2
  have hE : e^2 = c*f^2 := by
    simp [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, Complex.cpow_natCast, e,c,f] at hE' ⊢
    linear_combination hE'
  have hh : c*h = b*i := by
    simp [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, c,h,b,i] at hh' ⊢
    linear_combination hh'
  have steady (he : e = 0) (hs : f = 0 ∨ b = 0 ∧ c = 0) :
      ∀ k ∈ ewsConditions, (CoverageReading.complex E).condition env k := by
    intro k hk
    simp only [ewsConditions, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hs with hf | ⟨hb,hc⟩ <;> rcases hk with rfl | rfl | rfl <;> complex_guards
  have stationary (he : e = 0) (hs : f = 0 ∨ b = 0 ∧ c = 0) :
      ∃ v ∈ eulerWeightedComplexCharts, (CoverageReading.complex E).AppliesAt v env t := by
    have aux (keys : List Condition) (hk : ∀ k ∈ keys, (CoverageReading.complex E).condition env k) :
        ∀ k ∈ ewsConditions ++ keys, (CoverageReading.complex E).condition env k := by
      intro k hx
      exact (List.mem_append.1 hx).elim (steady he hs k) (hk k)
    rcases euler_weighted_stationary_chart g h i m with ⟨hh,hi⟩ | ⟨hi,ha | ⟨hh,hm⟩⟩ | hl | hr | ⟨hi,hD,hm⟩
    · refine ⟨constantChart, by simp [eulerWeightedComplexCharts], aux _ ?_, src.2⟩
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> complex_guards
    · refine ⟨affinePower, by simp [eulerWeightedComplexCharts], aux _ ?_, src.2⟩
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> complex_guards
    · have hconditions := aux ewsReciprocalConditions.tail.tail.tail (by
        intro k hk
        simp only [ewsReciprocalConditions, ewsConditions, List.cons_append, List.nil_append,
          List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl <;> complex_guards)
      have hA : g + h*t ≠ 0 := by
        have hsrc := src.2.self_of_nhds
        simp [CoverageReading.complex, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
          rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution,
          FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, HasValueOffCuts, Function.update,
          evalWithPowers, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed,
          CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, ← (show i = env "i" from rfl), hi, g,h] at hsrc
        exact (PowerDerivativeLaws.complexWithHeads E).ne_zero _ _ hsrc.1.2
      have hx : (g+h*t) ∈ Complex.slitPlane ∨ -(g+h*t) ∈ Complex.slitPlane := by
        simp only [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_pos, neg_ne_zero]
        by_cases hy : (g+h*t).im = 0
        · have hz : (g+h*t).re ≠ 0 := by
            intro hz
            exact hA (Complex.ext (by simpa using hz) (by simpa using hy))
          exact (lt_or_gt_of_ne hz).elim (fun h => .inr (.inl h)) (fun h => .inl (.inl h))
        · exact .inl (.inr hy)
      have hcont : Continuous (fun v : ℂ => g+h*v) := by fun_prop
      have make (negate : Bool) (hlocal : ∀ᶠ v in 𝓝 t,
          (if negate then -(g+h*v) else g+h*v) ∈ Complex.slitPlane) :
          (CoverageReading.complex E).AppliesAt (eulerWeightedAffineComplexLog negate) env t := by
        refine ⟨hconditions, ?_⟩
        filter_upwards [src.2, hlocal] with v hv hcut
        let I := FieldInterpretation.complex.withHeadInterpretation E
        let P := PowerExtension.complexWithHeads E
        change HasValueOffCuts I P .complex ["x"] (Function.update env "x" v)
          (.app2 .add (written).body (.app2 .mul (.int 0)
            (.pow (ewsSigned negate) (.app2 .div (.int 1) (.int 2)))))
        refine ⟨hv, trivial, ?_⟩
        cases negate <;> norm_num [ewsSigned, HasValueOffCuts, evalWithPowers, Function.update,
          I, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
          Expr.variesWith, Expr.varList, Expr.closed, PowerExtension.complexWithHeads, neg_add, g,h] at hcut ⊢ <;>
          exact .inr (.inl hcut)
      rcases hx with hx | hx
      · exact ⟨positiveLog, by simp [eulerWeightedComplexCharts], make false
          (hcont.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hx))⟩
      · exact ⟨negativeLog, by simp [eulerWeightedComplexCharts], make true
          (hcont.neg.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hx))⟩
    · refine ⟨rubi01_04_03Rule021EulerWeightedStationaryLower, by simp [eulerWeightedComplexCharts], aux _ ?_, src.2⟩
      intro k hk
      obtain rfl := List.mem_singleton.mp hk
      complex_guards
    · refine ⟨rubi01_04_03Rule021EulerWeightedStationaryRaise, by simp [eulerWeightedComplexCharts], aux _ ?_, src.2⟩
      intro k hk
      obtain rfl := List.mem_singleton.mp hk
      complex_guards
    · refine ⟨repeatedLog, by simp [eulerWeightedComplexCharts], aux _ ?_, src.2⟩
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> complex_guards
  by_cases hf : f = 0
  · exact stationary (by simpa [hf] using hE) (.inl hf)
  by_cases hc : c = 0
  · have he : e = 0 := by simpa [hc] using hE
    by_cases hb : b = 0
    · exact stationary he (.inr ⟨hb,hc⟩)
    have hi : i = 0 := (mul_eq_zero.mp (by simpa [hc] using hh.symm)).resolve_left hb
    refine ⟨affineRoot, by simp [eulerWeightedComplexCharts], ?_, src.2⟩
    intro k hk
    simp only [rubi01_04_03Rule021EulerWeightedAffineRoot, ewaConditions, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> complex_guards
  by_cases hD : b^2-4*a*c = 0
  · have parts (resonant : Bool) (hm : if resonant then 2*m+1 = 0 else 2*m+1 ≠ 0) :
        (CoverageReading.complex E).AppliesAt (eulerWeightedParts resonant) env t := by
      refine ⟨?_, src.2⟩
      intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact src.1 k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · complex_guards
      · complex_guards
      · cases resonant <;> complex_guards
    by_cases hm : 2*m+1 = 0
    · exact ⟨rubi01_04_03Rule021EulerWeightedLogParts, by simp [eulerWeightedComplexCharts], parts true hm⟩
    · exact ⟨rubi01_04_03Rule021EulerWeightedPowerParts, by simp [eulerWeightedComplexCharts], parts false hm⟩
  · refine ⟨ordinary, by simp [eulerWeightedComplexCharts], ?_, src.2⟩
    intro k hk
    have hk' : k ∈ (written).conditions ++ (ordinary).conditions.drop 5 := hk
    rcases List.mem_append.1 hk' with hk' | hk'
    · exact src.1 k hk'
    simp only [rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrintedNondegenerate,
      rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution,
      List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl | rfl
    · complex_guards
    · complex_guards
    · have hD' : b^2 + -4*a*c ≠ 0 := fun h => hD (by linear_combination h)
      complex_guards

/-- The complex charts jointly cover the written source off its varying cuts.
At the affine logarithmic order the two signs cover every nonzero weight. -/
theorem rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted_covered_by_variants_complex :
    (written).CoveredByVariants []
    [ordinary, affineRoot,
  rubi01_04_03Rule021EulerWeightedPowerParts, rubi01_04_03Rule021EulerWeightedLogParts,
  constantChart, affinePower, positiveLog, negativeLog, rubi01_04_03Rule021EulerWeightedStationaryLower,
  rubi01_04_03Rule021EulerWeightedStationaryRaise, repeatedLog] .complex := by
  refine ⟨by simp [eulerWeightedComplexCharts], ?_, ?_, fun E _ => euler_weighted_complex_partition E⟩
  · intro v hv
    simp only [eulerWeightedComplexCharts, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩
  · let env : String → ℂ := fun s => if s = "b" ∨ s = "h" then 2 else if s = "d" then 3 else if s = "e" then -1 else 1
    refine ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · norm_num [CoverageReading.complex, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff,
        Complex.cpow_natCast, Expr.closed, Expr.variesWith, Expr.varList, PrincipalDomain.complex]
    · filter_upwards [euler_sample_complex (-1) (by norm_num)] with v ⟨hV,hQ,hY⟩
      have hy : (3 + -v + ComplexFunctions.sqrt (1 + 2*v + v^2)) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.2 (.inl (by simpa using hY))
      norm_num [CoverageReading.complex, rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        rubi01_04_03Rule021QuadraticPowerTimesPowerOfSumOfXAndSqrtQuadraticSubstitution, env, Function.update,
        HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
        PowerExtension.complexWithHeads, intValue?_eq_some_iff, Complex.cpow_natCast, Expr.closed, Expr.variesWith, Expr.varList,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, hQ, hy, neg_mul]

end OSR.Rubi
