module

public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules004To067
public import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section
noncomputable section

/-! # Two binomials at a vanishing total-degree divisor

Positive integer powers satisfy the release integrability test, but
negative monomial order can still make `n (p+q)+1` zero. Splitting one
binomial instead of integrating by total degree avoids this divisor.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample
open OSR.Toolkit OSR.Toolkit.BinomialOrderSplitting Filter Topology

private def sample {𝕜 : Type} [Field 𝕜] (key : String) : 𝕜 :=
  if key = "n" then -(1 / 2) else if key = "a" then 2 else 1

/-- At `x = 1`, choose `a = 2`, `n = -1/2` and `b = c = d = p = q = 1`. -/
theorem rubi01_01_03_03Rule052TwoBinomialPowersReduction_not_holds_real :
    ¬ rubi01_01_03_03Rule052TwoBinomialPowersReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_03_03Rule052TwoBinomialPowersReduction
  let env : String → ℝ := sample
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_03Rule052TwoBinomialPowersReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_03_03Rule052TwoBinomialPowersReduction, env, sample, FieldInterpretation.real]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    change 0 < x at hx
    have hy : 0 < x ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hx _
    have h1 : 0 < 1 + x ^ (-(1 / 2) : ℝ) := by positivity
    have h2 : 0 < 2 + x ^ (-(1 / 2) : ℝ) := by positivity
    real_defined [r, rubi01_01_03_03Rule052TwoBinomialPowersReduction, env, sample, Function.update, hx, h1, h2, PowerExtension.real]
  · intro Φ
    real_defined [r, rubi01_01_03_03Rule052TwoBinomialPowersReduction, env, sample, FieldInterpretation.real, PowerExtension.real]

/-- At `x = 1`, choose `a = 2`, `n = -1/2` and `b = c = d = p = q = 1`. -/
theorem rubi01_01_03_03Rule052TwoBinomialPowersReduction_not_holds_complex :
    ¬ rubi01_01_03_03Rule052TwoBinomialPowersReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_03_03Rule052TwoBinomialPowersReduction
  let env : String → ℂ := sample
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_03Rule052TwoBinomialPowersReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_03_03Rule052TwoBinomialPowersReduction, env, sample, FieldInterpretation.complex]
  · have hc : ContinuousAt (fun z : ℂ => z ^ (-(1 / 2) : ℂ)) 1 := continuousAt_cpow_const (by simp)
    have h0 : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    have h1 : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ^ (-(1 / 2) : ℂ) ∈ Complex.slitPlane :=
      (continuousAt_const.add hc).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have h2 : ∀ᶠ x : ℂ in 𝓝 1, 2 + x ^ (-(1 / 2) : ℂ) ∈ Complex.slitPlane :=
      (continuousAt_const.add hc).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [h0, h1, h2] with x hx hB hA
    complex_defined [r, rubi01_01_03_03Rule052TwoBinomialPowersReduction, env, sample, hx, hA, hB, PowerExtension.complex]
  · intro Φ
    complex_defined [r, rubi01_01_03_03Rule052TwoBinomialPowersReduction, env, sample, FieldInterpretation.complex, PowerExtension.complex]

/-- Lower the first binomial order without dividing by the combined degree. -/
def rubi01_01_03_03Rule052TwoBinomialPowersReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_03_03Rule052TwoBinomialPowersReduction
    (.left .factor (.pow (binomial "c" "d" (.pow (.var "x") (.var "n"))) (.var "q")))
    "a" "b" (.pow (.var "x") (.var "n")) (.var "p")

theorem rubi01_01_03_03Rule052TwoBinomialPowersReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_03_03Rule052TwoBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponents .real :=
  splitOrder_reduction PowerDerivativeLaws.real rubi01_01_03_03Rule052TwoBinomialPowersReduction
    _ "a" "b" _ _ rfl rfl rfl rfl

theorem rubi01_01_03_03Rule052TwoBinomialPowersReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_03_03Rule052TwoBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    splitOrder_reduction PowerDerivativeLaws.complex rubi01_01_03_03Rule052TwoBinomialPowersReduction
      _ "a" "b" _ _ rfl rfl rfl rfl

/-- The split admits the same regular point at which the original divisor vanishes. -/
theorem rubi01_01_03_03Rule052TwoBinomialPowersReductionByBinomialOrderSplitting_instance_real :
    let env : String → ℝ := fun key => if key = "n" then -(1 / 2) else if key = "a" then 2 else 1
    (∀ c ∈ rubi01_01_03_03Rule052TwoBinomialPowersReductionByBinomialOrderSplitting.conditions,
      ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_03_03Rule052TwoBinomialPowersReductionByBinomialOrderSplitting.body := by
  real_defined [rubi01_01_03_03Rule052TwoBinomialPowersReductionByBinomialOrderSplitting, splitOrder, rubi01_01_03_03Rule052TwoBinomialPowersReduction, sample,
    Function.update, FieldInterpretation.real, PowerExtension.real]

/-- The split admits the same regular point at which the original divisor vanishes. -/
theorem rubi01_01_03_03Rule052TwoBinomialPowersReductionByBinomialOrderSplitting_instance_complex :
    let env : String → ℂ := fun key => if key = "n" then -(1 / 2) else if key = "a" then 2 else 1
    (∀ c ∈ rubi01_01_03_03Rule052TwoBinomialPowersReductionByBinomialOrderSplitting.conditions,
      ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_03_03Rule052TwoBinomialPowersReductionByBinomialOrderSplitting.body := by
  norm_num [rubi01_01_03_03Rule052TwoBinomialPowersReductionByBinomialOrderSplitting, splitOrder, rubi01_01_03_03Rule052TwoBinomialPowersReduction, sample,
    Function.update, FieldInterpretation.complex, PowerExtension.complex, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, Complex.mem_slitPlane_iff, Complex.one_cpow, Complex.div_re,
    Complex.div_im, Complex.normSq_apply]

end OSR.Rubi
