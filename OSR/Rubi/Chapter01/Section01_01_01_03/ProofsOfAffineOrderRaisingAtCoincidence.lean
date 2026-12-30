module

public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsByRaisingAnAffinePower
public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsOfAffineWeightSplitting
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules007To080AndUnreleasedRules071To073AndVersion4_16Rules007To068
import Mathlib.NumberTheory.Real.Irrational
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.Toolkit
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Determinants in irrational affine-power recurrences -/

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
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers, Expr.closed,
    List.lookup, List.head!])

private theorem affine_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

private theorem affine_two_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 2 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_two_complex : ∀ᶠ v : ℂ in 𝓝 0, 2 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num))

private theorem sample_irrational_real : ¬ ∃ q : ℚ, (-1 - Real.sqrt 2 : ℝ) = (q : ℝ) := by
  rintro ⟨q, hq⟩
  have h : Real.sqrt 2 = ((-1 - q : ℚ) : ℝ) := by push_cast; linarith
  exact irrational_sqrt_two ⟨-1 - q, h.symm⟩

private theorem sample_irrational_complex : ¬ ∃ q : ℚ, ((-1 - Real.sqrt 2 : ℝ) : ℂ) = (q : ℂ) := by
  rintro ⟨q, hq⟩
  exact sample_irrational_real ⟨q, by exact_mod_cast hq⟩

/-- The written recurrence with its numerical selectors and coefficient pattern. -/
def rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted : CalculusRule where
  id := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.id ++ "AsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:7"
  shape := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.shape
  x := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.x
  body := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.body
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")))) (.int (-1)))) (.var "I1"))))
  integrals := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.integrals
  independent := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.independent
  conditions := [.nrat (.var "p"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.priority
  description := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.description
  provenance := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.provenance

noncomputable def rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted.heads : List HeadSemantics := []

/-- With `p = -1 - √2` and both powered factors equal to `1+x`, the source is
regular near `0` but the written coefficient divides by `c*f-d*e = 0`. -/
theorem rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted.heads .real := by
  intro h
  let r := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -1 - Real.sqrt 2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) (I := FieldInterpretation.real.withHeadInterpretation .none)
    (P := PowerExtension.realWithHeads .none) (D := DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation .none) (PowerExtension.realWithHeads .none))
    (C := ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation .none) (PowerExtension.realWithHeads .none)) rfl ?_ env 0 ?_ ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted, env, sample_irrational_real, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction, env, Function.update, hv, hl, hv.ne', hl.ne', FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads]
  · intro Φ
    real_defined [r, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · exact h.2 .none (by simp [rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted.heads, HeadInterpretation.Admits])

/-- With `p = -1 - √2` and both powered factors equal to `1+x`, the source is
regular near `0` but the written coefficient divides by `c*f-d*e = 0`. -/
theorem rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted.heads .complex := by
  intro h
  let r := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then ((-1 - Real.sqrt 2 : ℝ) : ℂ) else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (D := fun σ e => HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none) .complex r.varyingVariables σ e)
    (C := ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none) .complex) rfl ?_ env 0 ?_ ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted, env, sample_irrational_complex, FieldInterpretation.complex, PowerExtension.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    have hi := sample_irrational_complex
    push_cast at hi
    simpa only [not_exists] using hi
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction, env]
  · exact (h.2 .none (by simp [rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted.heads, HeadInterpretation.Admits])).2.2

/-- Use the determinant-free reduction for this identical source integrand. -/
def rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionBySplittingAffineWeight : CalculusRule :=
  {rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted with
    id := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.id ++ "BySplittingAffineWeight"
    result := rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.result
    integrals := rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.integrals
    conditions := [.ne (.var "f") (.int 0)] }

private theorem split_weight_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.conditions rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.body rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.result rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionBySplittingAffineWeight, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight, ConditionHoldsWithPowers, DefinedWithPowers,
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

theorem rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionBySplittingAffineWeight_holds_real :
    rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.HoldsForAllExponents .real :=
  split_weight_holds FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionBySplittingAffineWeight_holds_complex :
    rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| split_weight_holds FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The written recurrence with its numerical selectors and coefficient pattern. -/
def rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted : CalculusRule where
  id := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.id ++ "AsPrinted"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:7"
  shape := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.shape
  x := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.x
  body := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.body
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")))) (.int (-1)))) (.var "I1")))
  integrals := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.integrals
  independent := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.independent
  conditions := [.nrat (.var "p"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.priority
  description := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.description
  provenance := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.provenance

noncomputable def rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted.heads : List HeadSemantics := []

/-- With `p = -1 - √2` and both powered factors equal to `1+x`, the source is
regular near `0` but the written coefficient divides by `c*f-d*e = 0`. -/
theorem rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted.heads .real := by
  intro h
  let r := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -1 - Real.sqrt 2 else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) (I := FieldInterpretation.real.withHeadInterpretation .none)
    (P := PowerExtension.realWithHeads .none) (D := DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation .none) (PowerExtension.realWithHeads .none))
    (C := ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation .none) (PowerExtension.realWithHeads .none)) rfl ?_ env 0 ?_ ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted, env, sample_irrational_real, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction, env, Function.update, hv, hl, hv.ne', hl.ne', FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads]
  · intro Φ
    real_defined [r, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction, env, FieldInterpretation.real, PowerExtension.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · exact h.2 .none (by simp [rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted.heads, HeadInterpretation.Admits])

/-- With `p = -1 - √2` and both powered factors equal to `1+x`, the source is
regular near `0` but the written coefficient divides by `c*f-d*e = 0`. -/
theorem rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted.heads .complex := by
  intro h
  let r := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then ((-1 - Real.sqrt 2 : ℝ) : ℂ) else if s = "b" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (D := fun σ e => HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none) .complex r.varyingVariables σ e)
    (C := ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none) .complex) rfl ?_ env 0 ?_ ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted, env, sample_irrational_complex, FieldInterpretation.complex, PowerExtension.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    have hi := sample_irrational_complex
    push_cast at hi
    simpa only [not_exists] using hi
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction, env]
  · exact (h.2 .none (by simp [rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted.heads, HeadInterpretation.Admits])).2.2

/-- Use the determinant-free reduction for this identical source integrand. -/
def rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionBySplittingAffineWeight : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionAsPrinted with
    id := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.id ++ "BySplittingAffineWeight"
    result := rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.result
    integrals := rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.integrals
    conditions := [.ne (.var "f") (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionBySplittingAffineWeight_holds_real :
    rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.HoldsForAllExponents .real :=
  split_weight_holds FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionBySplittingAffineWeight_holds_complex :
    rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionBySplittingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| split_weight_holds FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The written recurrence with its numerical selectors and coefficient pattern. -/
def rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted : CalculusRule where
  id := rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction.id ++ "AsPrinted"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:14"
  shape := rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction.shape
  x := rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction.x
  body := rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction.body
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int (-1)))) (.var "I1")))
  integrals := rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction.integrals
  independent := rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction.independent
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction.priority
  description := rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction.description
  provenance := rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction.provenance

/-- Either affine denominator can share its root with the numerator. -/
private theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted_fails_real (first : Bool) :
    ¬ rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted
  let env : String → ℝ := fun s => if s = "p" then -2 else if s = (if first then "c" else "a") then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction] at hi
    subst i
    rfl
  · cases first <;> real_defined [r, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [affine_real, affine_two_real] with v hl hh
    cases first <;> real_defined [r, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction, env, Function.update, hl, hl.ne', hh, hh.ne']
  · intro Φ
    cases first <;> real_defined [r, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- Either affine denominator can share its root with the numerator. -/
private theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted_fails_complex (first : Bool) :
    ¬ rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted
  let env : String → ℂ := fun s => if s = "p" then -2 else if s = (if first then "c" else "a") then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction] at hi
    subst i
    rfl
  · cases first <;> complex_defined [r, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction, env]
  · filter_upwards [affine_complex, affine_two_complex] with v hl hh
    cases first <;> complex_defined [r, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction, env, hl, Complex.slitPlane_ne_zero hl, hh, Complex.slitPlane_ne_zero hh]
  · intro Φ
    cases first <;> complex_defined [r, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted, rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction, env]

/-- At `x = 0` the source is regular, but the written result inverts a zero affine determinant. -/
theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted_fails_real true

/-- At `x = 0` the source is regular, but the written result inverts a zero affine determinant. -/
theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted.HoldsForAllExponents .complex :=
  rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted_fails_complex true

/-- Use the determinant-free reduction for this identical source integrand. -/
def rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionAsPrinted with
    id := rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction.id ++ "ByDifferentiatingReciprocalProduct"
    result := rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct.result
    integrals := rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct.integrals
    conditions := rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct.conditions }

theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct_holds_real :
    rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct_holds_real

theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct_holds_complex :
    rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct.HoldsForAllExponents .complex :=
  rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionByDifferentiatingReciprocalProduct_holds_complex

end OSR.Rubi
