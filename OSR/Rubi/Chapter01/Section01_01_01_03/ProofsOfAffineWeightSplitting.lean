module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.Toolkit
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Splitting an affine weight without a resultant

The last two affine factors are `1 + x`; the first is `1 + 2 x`.
The written determinant is zero, but the source is regular near `0`.
Splitting the linear weight in the coordinate `e + f*x` removes this divisor without changing the source.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + 2 * v := by
  have h : ContinuousAt (fun v : ℝ => 1 + 2 * v) 0 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + 2 * v ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + 2 * v) 0 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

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

/-- The written reduction with its original selectors. -/
def rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction with
    id := rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:6"
    conditions := [.gt (.int (-1)) (.var "p"),
      .or (.or (.ge (.var "n") (.int (-1))) (.int (.var "p"))) (.nint (.var "n")),
      .or (.or (.or (.ge (.var "n") (.int (-1))) (.int (.var "p"))) (.eq (.var "e") (.int 0))) (.ne (.var "c") (.int 0)),
      .or (.or (.or (.ge (.var "n") (.int (-1))) (.int (.var "p"))) (.eq (.var "e") (.int 0))) (.ge (.var "p") (.var "n")),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- With `p = -2` and both powered factors equal to `1+x`, the source is
regular near `0` but the written coefficient divides by `c*f-d*e = 0`. -/
theorem rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- With `p = -2` and both powered factors equal to `1+x`, the source is
regular near `0` but the written coefficient divides by `c*f-d*e = 0`. -/
theorem rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction, env]

/-- The written reduction with its original selectors. -/
def rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction with
    id := rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:6"
    conditions := [.gt (.int (-1)) (.var "p"),
      .or (.or (.ge (.var "n") (.int (-1))) (.int (.var "p"))) (.nint (.var "n")),
      .or (.or (.or (.ge (.var "n") (.int (-1))) (.int (.var "p"))) (.eq (.var "e") (.int 0))) (.ne (.var "c") (.int 0)),
      .or (.or (.or (.ge (.var "n") (.int (-1))) (.int (.var "p"))) (.eq (.var "e") (.int 0))) (.ge (.var "p") (.var "n")),
      .ne (.var "b") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "f") (.int 0)] }

/-- With `p = -2` and both powered factors equal to `1+x`, the source is
regular near `0` but the written coefficient divides by `c*f-d*e = 0`. -/
theorem rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- With `p = -2` and both powered factors equal to `1+x`, the source is
regular near `0` but the written coefficient divides by `c*f-d*e = 0`. -/
theorem rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction, env]

/-- Split the affine weight in the coordinate `e + f*x`, without dividing by the determinant. -/
def rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight : CalculusRule :=
  {rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted with
    id := rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction.id ++ "BySplittingAffineWeight"
    result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "f") (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "f") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))))] }

private theorem split_affine_weight_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.conditions rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.body rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.result rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  have hf : env "f" ≠ 0 := by tauto
  have hs : ∀ᶠ x in 𝓝 t, P.powDefined (env "e" + env "f" * x) (env "p" + 1) :=
    hF.2.mono fun x hx => K.defined_of_eq_add_int 1 hx (by push_cast; ring)
  refine ⟨by tauto, fun Φ h₁ h₂ => ⟨by tauto, ?_⟩⟩
  refine ((h₁.const_mul _).add (h₂.const_mul _)).congr_deriv ?_
  rw [K.pow_eq_pow_mul_of_eq_add_nat (K.ne_zero _ _ hF.2.self_of_nhds) (env "p" + 1) (env "p") 1 (by push_cast; ring), pow_one]
  generalize P.pow (env "c" + env "d" * t) (env "n") = U
  generalize P.pow (env "e" + env "f" * t) (env "p") = V
  field_simp
  ring

theorem rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight_holds_real :
    rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.HoldsForAllExponents .real :=
  split_affine_weight_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight_holds_complex :
    rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| split_affine_weight_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Split the affine weight in the coordinate `e + f*x`, without dividing by the determinant. -/
def rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionAsPrinted with
    id := rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction.id ++ "BySplittingAffineWeight"
    result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.pow (.var "f") (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "f") (.int (-1)))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))))] }

theorem rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight_holds_real :
    rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.HoldsForAllExponents .real :=
  split_affine_weight_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight_holds_complex :
    rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| split_affine_weight_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
