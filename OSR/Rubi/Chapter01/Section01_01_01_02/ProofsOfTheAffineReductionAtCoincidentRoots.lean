module

public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules025To050AndUnreleasedRule040AndVersion4_16Rules016To032
public import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section

/-! # The affine reduction at coincident roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

private theorem affine_sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

private theorem negative_half_not_integer : ¬ ∃ k : ℤ, -(1 / 2 : ℝ) = k := by
  rintro ⟨k, hk⟩
  have h : (2 : ℝ) * k = -1 := by linarith
  have h' : 2 * k = (-1 : ℤ) := by exact_mod_cast h
  omega

/-- With m = −2 and n = −1/2, proportional positive factors meet the printed tests;
its reduction coefficient still divides by zero. -/
theorem rubi01_01_01_02Rule029TwoLinearPowersReduction_not_holds_real :
    ¬ rubi01_01_01_02Rule029TwoLinearPowersReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_01_02Rule029TwoLinearPowersReduction
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then -(1 / 2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_02Rule029TwoLinearPowersReduction] at hi
    subst i; rfl
  · intro c hc
    simp only [r, rubi01_01_01_02Rule029TwoLinearPowersReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      real_defined [env, FieldInterpretation.real, intValue?_eq_some_iff, negative_half_not_integer]
  · filter_upwards [affine_sample_real] with v hv
    real_defined [r, rubi01_01_01_02Rule029TwoLinearPowersReduction, env, hv, FieldInterpretation.real]
  · intro Φ
    real_defined [r, rubi01_01_01_02Rule029TwoLinearPowersReduction, env]

/-- The same parameters also refute the complex principal-value reduction. -/
theorem rubi01_01_01_02Rule029TwoLinearPowersReduction_not_holds_complex :
    ¬ rubi01_01_01_02Rule029TwoLinearPowersReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_02Rule029TwoLinearPowersReduction
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then -(1 / 2) else 1
  have hhalf : ¬ ∃ k : ℤ, -(1 / 2 : ℂ) = k := by
    rintro ⟨k, hk⟩
    exact negative_half_not_integer ⟨k, by simpa [Complex.div_re, Complex.normSq_apply] using congrArg Complex.re hk⟩
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_02Rule029TwoLinearPowersReduction] at hi
    subst i; rfl
  · intro c hc
    simp only [r, rubi01_01_01_02Rule029TwoLinearPowersReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [env, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff, hhalf, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  · filter_upwards [affine_sample_complex] with v hv
    norm_num [r, rubi01_01_01_02Rule029TwoLinearPowersReduction, env, HasValueOffCuts, evalWithPowers, Function.update, Expr.variesWith,
      Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, FieldInterpretation.complex,
      PowerExtension.complex, hv]
  · intro Φ
    norm_num [r, rubi01_01_01_02Rule029TwoLinearPowersReduction, env, HasValueOffCuts, evalWithPowers, Function.update, Expr.variesWith,
      Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, FieldInterpretation.complex,
      PrincipalDomain.complex, intValue?_eq_some_iff, PowerExtension.complex, assignmentWithIntegralValues]

open OSR.Toolkit.BinomialOrderSplitting

/-- Lower the second affine order without using the affine determinant. -/
def rubi01_01_01_02Rule029TwoLinearPowersReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_01_02Rule029TwoLinearPowersReduction
    (.right (.pow (binomial "a" "b" (.var "x")) (.var "m")) .factor) "c" "d" (.var "x") (.var "n")

def rubi01_01_01_02Rule029TwoLinearPowersReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_02Rule029TwoLinearPowersReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_01_02Rule029TwoLinearPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule029TwoLinearPowersReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_01_02Rule029TwoLinearPowersReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_01_02Rule029TwoLinearPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule029TwoLinearPowersReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

end OSR.Rubi
