module

public import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsCoverageForWrittenCubicExpansion
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules053To076
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsPartialFractionsWithDefinedSquareRoots
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.PowersOfXOutOfSums
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section
noncomputable section

/-! # Domains of constant radicals in written expansions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem one_third_not_integer : ¬ ∃ k : ℤ, (1 / 3 : ℝ) = k := by
  rintro ⟨k, hk⟩
  have he : (3 : ℝ) * k = 1 := by linarith
  have he' : 3 * k = (1 : ℤ) := by exact_mod_cast he
  omega

/-- At `x = 0`, choose `a = 8`, `b = c = 1`, `d = -1`. The written relations hold, but a residual uses the constant power `(-1)^(1/3)`. -/
theorem rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten_not_holds_real :
    ¬ rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten
  let env : String → ℝ := fun k => if k = "a" then 8 else if k = "d" then -1 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_ r.integrals[1]! ?_ ?_
  · real_defined [r, rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten, rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansion, env, intValue?_eq_some_iff]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 - v ^ 3 :=
      (show ContinuousAt (fun v : ℝ => 1 - v ^ 3) 0 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hA : ∀ᶠ v : ℝ in 𝓝 0, 0 < 8 + v ^ 3 :=
      (show ContinuousAt (fun v : ℝ => 8 + v ^ 3) 0 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [hA, hQ] with v hA hQ
    have hs := (Real.sqrt_pos.2 hQ).ne'
    have hd := sub_nonneg.1 hQ.le
    real_defined [r, rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten, rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansion, env, Function.update, FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, intValue?_eq_some_iff, hA.le, hQ.le, hA.ne', hQ.ne', hs, hd, ← sub_eq_add_neg]
  · simp [r, rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten, rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansion]
  · real_defined [r, rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten, rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansion, env, Function.update, intValue?_eq_some_iff, one_third_not_integer, FieldInterpretation.real, PowerExtension.real]

/-- The written selectors imply that the constant principal root is nonzero. -/
theorem rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten_holds_complex :
    rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten.HoldsForAllExponents .complex := by
  intro env hcs t hF
  have hw := rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAnyCoefficients_holds_complex
  refine hw env ?_ t hF
  intro c hc
  have hn := hcs _ (List.mem_cons_self ..)
  have he := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [ConditionHoldsWithPrincipalValues, evalWithPowers, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_zero, neg_one_mul] at hn he
  replace hn := hn.2.2
  replace he := he.2.2
  have hbc : env "b" * env "c" ≠ 0 := by
    intro hz
    apply hn
    linear_combination 9 * hz - he
  have had : env "a" * env "d" ≠ 0 := by
    intro hz
    apply hbc
    have hz' : 8 * (env "b" * env "c") = 0 := by linear_combination he - hz
    exact (mul_eq_zero.mp hz').resolve_left (by norm_num)
  have ha := left_ne_zero_of_mul had
  have hb := left_ne_zero_of_mul hbc
  have hc' := right_ne_zero_of_mul hbc
  have hd := right_ne_zero_of_mul had
  have hroot : ComplexFunctions.sqrt (env "d" * (env "c")⁻¹) ≠ 0 := by
    rw [ne_eq, complex_sqrt_eq_zero]
    exact (mul_ne_zero hd (inv_ne_zero hc'))
  simp only [rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAnyCoefficients, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  any_goals solve
    | apply hcs
      simp [rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten, rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansion]
  all_goals complex_defined [hc', hroot, intValue?_eq_some_iff, ha, hb, hd]

/-- At `x = 1`, choose `c = 2`, `a = b = d = 1` and the auxiliary sign `s = 1`. The residual uses the real square root of `-1`. -/
theorem rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion_not_holds_real :
    ¬ rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion.heads .real := by
  let r := rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion
  let env : String → ℝ := fun k => if k = "c" then 2 else 1
  intro h
  have hm := h.2 (functionsEqualOne ℝ) (by simp [HeadInterpretation.Admits, rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion.heads])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ r.integrals[0]! ?_ ?_ hm
  · real_defined [r, rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion, env, functionsEqualOne, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers, intValue?_eq_some_iff]
  · filter_upwards [real_bases_near_one 4] with v ⟨_, hA, hQ⟩
    have hs := (Real.sqrt_pos.2 hQ).ne'
    real_defined [r, rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion, env, functionsEqualOne, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, intValue?_eq_some_iff, hA.le, hQ.le, hA.ne', hQ.ne', hs]
  · simp [r, rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion]
  · real_defined [r, rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion, env, functionsEqualOne, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers, Function.update, intValue?_eq_some_iff]

/-- A constant principal square root exists even on the negative real axis. -/
theorem rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion_holds_complex :
    rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion.heads .complex := by
  have hw := rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot_holds_complex
  refine ⟨hw.1, fun E hE => ⟨by simp [rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion], by simp [rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion], ?_⟩⟩
  intro env hcs t hF
  refine (hw.2 E hE).2.2 env ?_ t hF
  intro c hc
  have hb : env "b" ≠ 0 := by
    simpa only [evalWithPowers, Int.cast_zero] using (hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion])).2.2
  simp only [rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansionWithDefinedRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  any_goals solve
    | apply hcs
      simp [rubi01_01_03_04Rule053XSquaredOverProductOfQuarticBinomialAndSqrtQuarticBinomialExpansion]
  complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, hb, intValue?_eq_some_iff]

end OSR.Rubi
