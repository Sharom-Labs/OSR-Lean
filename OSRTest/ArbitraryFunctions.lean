module

public import OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRules002To038WithFunctionFactor
public import OSR.Rubi.Chapter01.Section01_04_01.ProofsRules006To078WithFunctionsInPlaceOfConstants
public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules051To100WithFunctionsInPlaceOfConstants
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rules with functions `u(x)` and `v(x)` cover every function

Each theorem below takes a rule at given parameters with exponents that are not integers and gives
its statement for **every** function `u : ℝ → ℝ`, in plain Mathlib terms.  The examples then use it
for functions that a statement about constants, or about smooth functions only, would leave out:
`sin x`, also at a point where it is 0, `|x - 1| + 1` at `x = 1`, where it isn't differentiable, and
a function with a jump.

* `binomial_with_any_factor`: `OSR.Toolkit.ArbitraryFactor`, RUBI 1.1.1.1 #2 with `p = 1/2`;
* `binomial_with_constant_factor`: `OSR.Toolkit.WithoutHeads`, the same rule for a constant `u` in
  an interpretation with functions;
* `sine_powers_of_any_function`: `OSR.Toolkit.ArbitraryFunctions`, RUBI 4.7.9 #53 with `p = 1/2` and
  `q = 1/3`, where `v(x)` is inside a sine;
* `linear_powers_of_any_function`: `OSR.Toolkit.FactorOfArbitraryFunction`, RUBI 1.4.1 #39 with
  `m = n = 1/2`, where `v(x)` is in the result as well.
-/

namespace OSRTest.ArbitraryFunctions

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The functions `f "u"` and `f "v"`, defined everywhere. -/
noncomputable def functionValues (f : String → ℝ → ℝ) : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fn := fun n l => f n (l.headD 0), fnDefined := fun _ _ => True }

/-! ### A factor -/

/-- The parameters `b = n = 1`, `p = 1/2`, `a = 0`, and the constant `u = 3`. -/
noncomputable def binomialParameters : String → ℝ
  | "b" | "n" => 1
  | "p" => 1 / 2
  | "u" => 3
  | _ => 0

open OSR.Rubi in
/-- `∫ u(x) √(0 + x) dx = ∫ u(x) √x dx` at every `t > 0`, for every function `u`. -/
theorem binomial_with_any_factor (u : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (Φ : ℝ → ℝ)
    (h : HasDerivAt Φ (u t * (1 * t ^ (1 : ℝ)) ^ (1 / 2 : ℝ)) t) :
    HasDerivAt Φ (u t * (0 + 1 * t ^ (1 : ℝ)) ^ (1 / 2 : ℝ)) t := by
  have H := rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor_holds_real.2 (functionValues fun _ => u)
    (by simp [HeadInterpretation.Admits, rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor.heads])
  have hd : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation (functionValues fun _ => u))
      (PowerExtension.realWithHeads (functionValues fun _ => u))
      (Function.update binomialParameters "x" v) rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor.body := by
    filter_upwards [lt_mem_nhds ht] with v hv
    simp [rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, binomialParameters, functionValues,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hv]
  have := ((H binomialParameters (by
    simp [rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor, rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, binomialParameters]) t hd).2
      (fun _ => Φ) (by
        simpa [rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor, rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting, evalWithPowers, evalArgumentsWithPowers, binomialParameters, functionValues,
          FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] using h)).2
  simpa [rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewritingFunctionFactor, rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting, evalWithPowers, evalArgumentsWithPowers, binomialParameters, functionValues,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, assignmentWithIntegralValues] using this

/-- `u(x) = sin x` at `x = 1`. -/
example (Φ : ℝ → ℝ) (h : HasDerivAt Φ (Real.sin 1 * (1 * 1 ^ (1 : ℝ)) ^ (1 / 2 : ℝ)) 1) :
    HasDerivAt Φ (Real.sin 1 * (0 + 1 * 1 ^ (1 : ℝ)) ^ (1 / 2 : ℝ)) 1 :=
  binomial_with_any_factor Real.sin one_pos Φ h

/-- `u(x) = sin x` at `x = π`, where `u` is 0 but not constant. -/
example (Φ : ℝ → ℝ) (h : HasDerivAt Φ 0 Real.pi) :
    HasDerivAt Φ (Real.sin Real.pi * (0 + 1 * Real.pi ^ (1 : ℝ)) ^ (1 / 2 : ℝ)) Real.pi :=
  binomial_with_any_factor Real.sin Real.pi_pos Φ (by simpa using h)

/-- `|x - 1| + 1` has no derivative at `x = 1`. -/
theorem not_differentiableAt_abs_sub_one :
    ¬ DifferentiableAt ℝ (fun x : ℝ => |x - 1| + 1) 1 := fun h => by
  have h₁ : DifferentiableAt ℝ (fun x : ℝ => |x - 1|) (0 + 1) := by
    simpa using h.sub_const 1
  have h₂ := h₁.comp (0 : ℝ) (differentiableAt_id.add_const 1)
  exact not_differentiableAt_abs_zero (by simpa [Function.comp_def] using h₂)

/-- `u(x) = |x - 1| + 1` at `x = 1`, where `u` isn't differentiable. -/
example (Φ : ℝ → ℝ)
    (h : HasDerivAt Φ ((|(1 : ℝ) - 1| + 1) * (1 * 1 ^ (1 : ℝ)) ^ (1 / 2 : ℝ)) 1) :
    HasDerivAt Φ ((|(1 : ℝ) - 1| + 1) * (0 + 1 * 1 ^ (1 : ℝ)) ^ (1 / 2 : ℝ)) 1 :=
  binomial_with_any_factor (fun x => |x - 1| + 1) one_pos Φ h

open OSR.Rubi in
/-- The rule for the constant `u = 3`, read in an interpretation with functions. -/
theorem binomial_with_constant_factor (f : String → ℝ → ℝ) {t : ℝ} (ht : 0 < t) (Φ : ℝ → ℝ)
    (h : HasDerivAt Φ (3 * (1 * t ^ (1 : ℝ)) ^ (1 / 2 : ℝ)) t) :
    HasDerivAt Φ (3 * (0 + 1 * t ^ (1 : ℝ)) ^ (1 / 2 : ℝ)) t := by
  have H := (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_real.off_all_cuts_real).2 (functionValues f)
    (by simp [HeadInterpretation.Admits])
  have hd : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation (functionValues f))
      (PowerExtension.realWithHeads (functionValues f))
      (Function.update binomialParameters "x" v) rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.body := by
    filter_upwards [lt_mem_nhds ht] with v hv
    simp [rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting, DefinedWithPowers, evalWithPowers, binomialParameters, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hv]
  have := ((H binomialParameters (by
    simp [rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, binomialParameters]) t hd).2 (fun _ => Φ) (by
      simpa [rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting, evalWithPowers, binomialParameters, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] using h)).2
  simpa [rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting, evalWithPowers, binomialParameters, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, assignmentWithIntegralValues] using this

/-! ### Functions anywhere in the integrand -/

/-- The parameters `p = 1/2` and `q = 1/3`. -/
noncomputable def sineParameters : String → ℝ
  | "p" => 1 / 2
  | "q" => 1 / 3
  | _ => 0

open OSR.Rubi in
/-- `∫ u sin(v)^(1/2) sin(v)^(1/3) dx = ∫ u sin(v)^(1/2 + 1/3) dx` for all functions `u(x)` and
`v(x)`, at every point near which `sin(v(x)) > 0`. -/
theorem sine_powers_of_any_function (u v : ℝ → ℝ) {t : ℝ} (ht : ∀ᶠ x in 𝓝 t, 0 < Real.sin (v x))
    (Φ : ℝ → ℝ) (h : HasDerivAt Φ (u t * Real.sin (v t) ^ (1 / 2 + 1 / 3 : ℝ)) t) :
    HasDerivAt Φ (u t * Real.sin (v t) ^ (1 / 2 : ℝ) * Real.sin (v t) ^ (1 / 3 : ℝ)) t := by
  let f : String → ℝ → ℝ := fun n => if n = "u" then u else v
  have H := rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables_holds_real.2 (functionValues f)
    (by simp [HeadInterpretation.Admits, rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables.heads])
  have hd : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation (functionValues f))
      (PowerExtension.realWithHeads (functionValues f))
      (Function.update sineParameters "x" x) rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables.body := by
    filter_upwards [ht] with x hx
    simp [rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, sineParameters,
      functionValues, f, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real, hx]
  have := ((H sineParameters (by simp [rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables]) t hd).2 (fun _ => Φ) (by
    simpa [rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables,
      rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting, evalWithPowers, evalArgumentsWithPowers, sineParameters, functionValues, f,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real] using h)).2
  simpa [rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables,
      rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewriting, evalWithPowers, evalArgumentsWithPowers, sineParameters, functionValues, f,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real, assignmentWithIntegralValues] using this

/-- `u(x) = x - 1`, which is 0 at `x = 1`, and `v(x) = |x - 1| + 1`, which has no derivative
there. -/
example (Φ : ℝ → ℝ) (h : HasDerivAt Φ 0 1) :
    HasDerivAt Φ (((1 : ℝ) - 1) * Real.sin (|(1 : ℝ) - 1| + 1) ^ (1 / 2 : ℝ) *
      Real.sin (|(1 : ℝ) - 1| + 1) ^ (1 / 3 : ℝ)) 1 := by
  refine sine_powers_of_any_function (fun x => x - 1) (fun x => |x - 1| + 1) ?_ Φ (by simpa using h)
  have hc : ContinuousAt (fun x : ℝ => Real.sin (|x - 1| + 1)) 1 := by fun_prop
  refine hc.eventually (lt_mem_nhds ?_)
  simpa using Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])

/-! ### A function in the result -/

/-- The parameters `a = 2`, `b = 3`, and `variableM = n = 1/2`. -/
noncomputable def linearParameters : String → ℝ
  | "a" => 2
  | "b" => 3
  | "m" | "n" => 1 / 2
  | _ => 0

open OSR.Rubi in
/-- `∫ u √(2 v) √(3 v) dx = 2 √(3 v) / √(2 v) ∫ u v dx` for all functions `u(x)` and `v(x)`, at
every point near which `v(x) > 0`. -/
theorem linear_powers_of_any_function (u v : ℝ → ℝ) {t : ℝ} (ht : ∀ᶠ x in 𝓝 t, 0 < v x)
    (Φ : ℝ → ℝ) (h : HasDerivAt Φ (u t * v t ^ (1 / 2 + 1 / 2 : ℝ)) t) :
    HasDerivAt (fun x => 2 ^ (1 / 2 + 1 / 2 : ℝ) * (3 * v x) ^ (1 / 2 : ℝ) *
      ((2 * v x) ^ (1 / 2 : ℝ))⁻¹ * Φ x)
      (u t * (2 * v t) ^ (1 / 2 : ℝ) * (3 * v t) ^ (1 / 2 : ℝ)) t := by
  let f : String → ℝ → ℝ := fun n => if n = "u" then u else v
  have H := rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables_holds_real.2 (functionValues f)
    (by simp [HeadInterpretation.Admits, rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables.heads])
  have hd : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation (functionValues f))
      (PowerExtension.realWithHeads (functionValues f))
      (Function.update linearParameters "x" x) rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables.body := by
    filter_upwards [ht] with x hx
    simp [rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, linearParameters,
      functionValues, f, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hx]
  have hc : ∀ c ∈ rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation (functionValues f)) (PowerExtension.realWithHeads (functionValues f))
        linearParameters c := by
    simp only [rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables, List.mem_singleton, forall_eq, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      true_and, and_self]
    exact ⟨1, ((FieldInterpretation.real.withHeadInterpretation (functionValues f)).toInt?_eq _ _).2 (by
      norm_num [linearParameters])⟩
  have := ((H linearParameters hc t hd).2 (fun _ => Φ) (by
    simpa [rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables,
      rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting, evalWithPowers, evalArgumentsWithPowers, linearParameters, functionValues, f,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] using h)).2
  simpa [rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables,
      rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting, evalWithPowers, evalArgumentsWithPowers, linearParameters, functionValues, f,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, assignmentWithIntegralValues, Real.rpow_neg_one] using this

/-- `v(x)` jumps from 1 to 2 at `x = 0`.  The factor `√(3 v) / √(2 v)` doesn't. -/
example (Φ : ℝ → ℝ)
    (h : HasDerivAt Φ (1 * (if (0 : ℝ) < 0 then 1 else 2) ^ (1 / 2 + 1 / 2 : ℝ)) 0) :
    HasDerivAt (fun x : ℝ => 2 ^ (1 / 2 + 1 / 2 : ℝ) * (3 * if x < 0 then 1 else 2) ^ (1 / 2 : ℝ) *
      ((2 * if x < 0 then 1 else 2) ^ (1 / 2 : ℝ))⁻¹ * Φ x)
      (1 * (2 * if (0 : ℝ) < 0 then 1 else 2) ^ (1 / 2 : ℝ) *
        (3 * if (0 : ℝ) < 0 then 1 else 2) ^ (1 / 2 : ℝ)) 0 :=
  linear_powers_of_any_function (fun _ => 1) (fun x => if x < 0 then 1 else 2)
    (.of_forall fun x => by split_ifs <;> norm_num) Φ h

end OSRTest.ArbitraryFunctions
