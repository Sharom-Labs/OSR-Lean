module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Refutations at exponent minus one

A power-to-power term in the written result divides by `p + 1`.
The witnesses here have regular sources, including an open neighborhood of the point.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.sqrt, Complex.cpow_neg_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    assignmentWithIntegralValues])

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction_not_holds_real :
    ¬ rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "n" then -1 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction, env] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction, env]
  · have hX : ∀ᶠ v : ℝ in 𝓝 1, 0 < v :=
      (show ContinuousAt (fun v : ℝ => v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hX] with v hX
    real_defined [r, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction, env, hX, hX.ne']
  · intro Φ
    real_defined [r, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction_not_holds_complex :
    ¬ rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "n" then -1 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction, env] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction, env]
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hA : ∀ᶠ v : ℂ in 𝓝 1, 1 + v⁻¹ ∈ Complex.slitPlane :=
      (continuousAt_const.add (continuousAt_inv₀ (one_ne_zero : (1 : ℂ) ≠ 0))).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hX, hA] with v hX hA
    complex_defined [r, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction, env, hX, hA, Complex.slitPlane_ne_zero hX]
  · intro Φ
    complex_defined [r, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction_not_holds_real :
    ¬ rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "n" then -1 else if s = "non2" then -(1 / 2) else if s = "a1" ∨ s = "a2" then 2 else if s = "b2" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction, env] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction, env]
  · have hX : ∀ᶠ v : ℝ in 𝓝 1, 0 < v :=
      (show ContinuousAt (fun v : ℝ => v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hpow := Real.continuousAt_rpow_const 1 (-(1 / 2)) (.inl one_ne_zero)
    have hB : ∀ᶠ v : ℝ in 𝓝 1, 0 < 2 - v ^ (-(1 / 2) : ℝ) :=
      (continuousAt_const.sub hpow).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hX, hB] with v hX hB
    have hA : 0 < 2 + v ^ (-(1 / 2) : ℝ) := by positivity
    real_defined [r, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction, env, hX, hA, hB, sub_eq_add_neg, PowerExtension.real]
    exact Or.inl (sub_pos.mp hB)
  · intro Φ
    real_defined [r, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction_not_holds_complex :
    ¬ rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "n" then -1 else if s = "non2" then -(1 / 2) else if s = "a1" ∨ s = "a2" then 2 else if s = "b2" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction, env] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction, env]
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hpow : ContinuousAt (fun v : ℂ => v ^ (-(1 / 2) : ℂ)) 1 :=
      continuousAt_id.cpow continuousAt_const (by simp)
    have hA : ∀ᶠ v : ℂ in 𝓝 1, 2 + v ^ (-(1 / 2) : ℂ) ∈ Complex.slitPlane :=
      (continuousAt_const.add hpow).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hB : ∀ᶠ v : ℂ in 𝓝 1, 2 - v ^ (-(1 / 2) : ℂ) ∈ Complex.slitPlane :=
      (continuousAt_const.sub hpow).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hX, hA, hB] with v hX hA hB
    complex_defined [r, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction, env, hX, hA, hB, sub_eq_add_neg]
    exact Or.inl (by simpa only [sub_eq_add_neg] using hB)
  · intro Φ
    complex_defined [r, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction, env]

end OSR.Rubi
