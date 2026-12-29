module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To016WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules008To024WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.Toolkit
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Affine expansions with a zero constant base

When the denominator and a powered factor share a root, the written
result evaluates a positive variable power at zero. Instead, use their
constant ratio and shift the order of the powered factor by one.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

private theorem affine_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansion with
    id := rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansion.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:15"
    conditions := [.int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)),
      .gt (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "h") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- The source is regular at `0`, but a positive variable power in the result has zero base. -/
theorem rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then 3 else if s = "b" then 2 else if s = "h" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real]
  · have h2 : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + 2 * v :=
      (show ContinuousAt (fun v : ℝ => 1 + 2 * v) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [affine_real, h2] with v hv h2
    real_defined [r, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv, h2, h2.ne', Real.sqrt_pos.2 h2]
  · intro Φ
    real_defined [r, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The source is regular at `0`, but a positive variable power in the result has zero base. -/
theorem rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then 3 else if s = "b" then 2 else if s = "h" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansion, env]
  · have h2 : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + 2 * v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + 2 * v) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [affine_complex, h2] with v hv h2
    complex_defined [r, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansion, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansion, env]

/-- Shift the coincident powered factor and keep both powers on their original branches. -/
def rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAtCoincidentDenominatorRoot : CalculusRule :=
  {rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansion with
    id := rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansion.id ++ "AtCoincidentDenominatorRoot"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "f") (.int (-1)))) (.app2 .add (.var "g") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "h") (.var "c")) (.pow (.var "d") (.int (-1))))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "f") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1)))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
    conditions := [.ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.var "e")))) (.int 0)] }

private theorem split_on_collision {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAtCoincidentDenominatorRoot.conditions
      rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAtCoincidentDenominatorRoot.body rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAtCoincidentDenominatorRoot.result rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAtCoincidentDenominatorRoot.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAtCoincidentDenominatorRoot, rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "n" = n, env "g" = g, env "h" = h at *
  obtain ⟨hd, hf, hdet⟩ := hcs
  obtain ⟨⟨hU, hV⟩, hW⟩ := hF
  have hN := hV.mono fun _ hx => K.defined_add_neg_one hx
  have hV0 := K.ne_zero _ _ hV.self_of_nhds
  have hInv : (e + f * t)⁻¹ = d * f⁻¹ * (c + d * t)⁻¹ := by
    calc
      (e + f * t)⁻¹ = (f * (c + d * t) * d⁻¹)⁻¹ := by
        congr 1
        field_simp [hd]
        linear_combination -hdet
      _ = _ := by simp only [mul_inv_rev, inv_inv]; ring
  refine ⟨by tauto, fun Φ h₁ h₂ => ⟨by tauto, ?_⟩⟩
  refine ((h₁.const_mul _).add (h₂.const_mul _)).congr_deriv ?_
  rw [hInv, K.pow_eq_pow_mul_of_eq_add_nat hV0 n (n + -1) 1 (by push_cast; ring), pow_one]
  generalize P.pow (a + b * t) m = X, P.pow (c + d * t) (n + -1) = Y
  field_simp [hd, hf, hV0]
  ring

theorem rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAtCoincidentDenominatorRoot_holds_real :
    rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAtCoincidentDenominatorRoot.HoldsForAllExponents .real :=
  split_on_collision FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAtCoincidentDenominatorRoot_holds_complex :
    rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionAtCoincidentDenominatorRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| split_on_collision FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The written rule under the original mathematical selectors. -/
def rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted : CalculusRule :=
  {rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansion with
    id := rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:15"
    conditions := [.int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)),
      .gt (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "h") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- The source is regular at `0`, but a positive variable power in the result has zero base. -/
theorem rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "m" then -2 else if s = "n" then 3 else if s = "b" then 2 else if s = "h" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real]
  · have h2 : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + 2 * v :=
      (show ContinuousAt (fun v : ℝ => 1 + 2 * v) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [affine_real, h2] with v hv h2
    real_defined [r, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Function.update, hv, hv.ne', Real.sqrt_pos.2 hv, h2, h2.ne', Real.sqrt_pos.2 h2]
  · intro Φ
    real_defined [r, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansion, env, FieldInterpretation.real, PowerExtension.real]

/-- The source is regular at `0`, but a positive variable power in the result has zero base. -/
theorem rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted
  let env : String → ℂ := fun s => if s = "m" then -2 else if s = "n" then 3 else if s = "b" then 2 else if s = "h" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansion, env]
  · have h2 : ∀ᶠ v in 𝓝 (0 : ℂ), 1 + 2 * v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + 2 * v) 0 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
    filter_upwards [affine_complex, h2] with v hv h2
    complex_defined [r, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansion, env, intValue?_eq_some_iff, hv, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero, h2, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAsPrinted, rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansion, env]

/-- Shift the coincident powered factor and keep both powers on their original branches. -/
def rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAtCoincidentDenominatorRoot : CalculusRule :=
  {rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansion with
    id := rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansion.id ++ "AtCoincidentDenominatorRoot"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "f") (.int (-1)))) (.app2 .add (.var "g") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "h") (.var "c")) (.pow (.var "d") (.int (-1))))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "f") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int (-1)))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
    conditions := [.ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .eq (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.var "e")))) (.int 0)] }

theorem rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAtCoincidentDenominatorRoot_holds_real :
    rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAtCoincidentDenominatorRoot.HoldsForAllExponents .real :=
  split_on_collision FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAtCoincidentDenominatorRoot_holds_complex :
    rubi01_01_01_04Version4_16Rule015TwoLinearPowersTimesLinearOverLinearExpansionAtCoincidentDenominatorRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| split_on_collision FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
