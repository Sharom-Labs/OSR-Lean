module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_12.StatedRules001To010
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutOpenMap
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.Secant
import OSR.Toolkit.Sine
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CalculusRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.Section04_03_09.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate : CalculusRule := { rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction with
  id := "integration.rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate"
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "c")) (Toolkit.variableExpression "d")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "b")) (Toolkit.variableExpression "e"))) (Toolkit.integerExpression 0))] ++ [.eq (.var "e") (.int 0)] }

theorem rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.conditions rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.body rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.result rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.integrals
  intro env guards t source
  have he := guards _ (show rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.conditions[1]! ∈ rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.conditions by simp [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction])
  norm_num [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction,Condition.Holds,Defined,eval,FieldInterpretation.complex] at he
  have g := guards _ (show rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.conditions[0]! ∈ rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.conditions by simp [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction])
  norm_num [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction,Condition.Holds,Defined,eval,FieldInterpretation.complex,he] at g
  have hc : env "c" ≠ 0 := by intro h; simp [h] at g
  have coef : 2*env "c"*env "d"*((env "c")⁻¹*(1/2)) = env "d" := by field_simp [hc]
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    simpa [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction,Defined,eval,FieldInterpretation.complex] using hv
  · filter_upwards [source] with v hv
    norm_num [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction,Defined,eval,FieldInterpretation.complex] at hv
    norm_num [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hc,hv]
  · have h := slopes _ (show rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.integrals[0]! ∈ rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.integrals by simp [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction])
    norm_num [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction,eval,FieldInterpretation.complex] at h
    norm_num [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction,eval,FieldInterpretation.complex,assignmentWithIntegralValues,he,coef]
    exact h.const_mul _

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def Section04_03_12.sampleWithBEOne (s : String) : ℂ := if s = "b" ∨ s = "e" then 1 else 0

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

noncomputable def Section04_03_12.sampleWithPhaseMinusHalfPi (s : String) : ℝ :=
  if s="a" then -(Real.pi/2) else if s="c" ∨ s="d" then 1 else 0

/-- At x=0, the phase is -π/2. Its sine stays nonzero nearby, but its
real logarithm has no value there, even though its coefficient is zero. -/
theorem rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate_not_holds_real_integer_exponents : ¬ rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.Holds .real := by
  apply not_reductionHolds_of_result_undefined (I := FieldInterpretation.real) (x := "x")
    (cs := rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.conditions) (F := rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.body)
    (G := rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.result) (ints := rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate.integrals) Section04_03_12.sampleWithPhaseMinusHalfPi 0
    (Φ := fun _ _ => 0)
  · norm_num [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction,Section04_03_12.sampleWithPhaseMinusHalfPi, Condition.Holds,Defined,eval,FieldInterpretation.real]
  · have h : ContinuousAt (fun z : ℝ => Real.sin (-(Real.pi/2) + z^2)) 0 := by fun_prop
    filter_upwards [h.eventually_ne (by simp : Real.sin (-(Real.pi/2) + (0:ℝ)^2) ≠ 0)] with z hz
    simpa [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction,Section04_03_12.sampleWithPhaseMinusHalfPi,Defined,eval,FieldInterpretation.real] using hz
  · intro j hj
    simp only [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction,List.mem_singleton] at hj
    subst j
    simpa [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction,Section04_03_12.sampleWithPhaseMinusHalfPi,eval,FieldInterpretation.real, Real.cot_eq_cos_div_sin] using
      (hasDerivAt_const (0:ℝ) (0:ℝ))
  · norm_num [rubi04_03_12Rule006LinearTimesCotOfQuadraticReductionNondegenerate,rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction,Section04_03_12.sampleWithPhaseMinusHalfPi,assignmentWithIntegralValues,Defined,eval,FieldInterpretation.real]

end

section
attribute [local simp] _root_.OSR.Toolkit.real_sin_one_pos _root_.OSR.Toolkit.sqrt_sin_one_ne_zero _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.real_cos_one_pos _root_.OSR.Toolkit.sqrt_pi_div_six_mul_cot_one_ne_zero
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.real_sin_one_pos,_root_.OSR.Toolkit.real_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.12 #1: rewriting as the same integral. -/
theorem rubi04_03_12Rule001PowerOfTanOfQuadraticUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_12Rule001PowerOfTanOfQuadraticUnevaluated.conditions
      rubi04_03_12Rule001PowerOfTanOfQuadraticUnevaluated.body rubi04_03_12Rule001PowerOfTanOfQuadraticUnevaluated.result
      rubi04_03_12Rule001PowerOfTanOfQuadraticUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_12Rule001PowerOfTanOfQuadraticUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_03_12Rule001PowerOfTanOfQuadraticUnevaluated_holds_real : rubi04_03_12Rule001PowerOfTanOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_12Rule001PowerOfTanOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_12Rule001PowerOfTanOfQuadraticUnevaluated_holds_complex : rubi04_03_12Rule001PowerOfTanOfQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_12Rule001PowerOfTanOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.3.12 #2: rewriting as the same integral. -/
theorem rubi04_03_12Rule002PowerOfCotOfQuadraticUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_12Rule002PowerOfCotOfQuadraticUnevaluated.conditions
      rubi04_03_12Rule002PowerOfCotOfQuadraticUnevaluated.body rubi04_03_12Rule002PowerOfCotOfQuadraticUnevaluated.result
      rubi04_03_12Rule002PowerOfCotOfQuadraticUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_12Rule002PowerOfCotOfQuadraticUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_03_12Rule002PowerOfCotOfQuadraticUnevaluated_holds_real : rubi04_03_12Rule002PowerOfCotOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_12Rule002PowerOfCotOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_12Rule002PowerOfCotOfQuadraticUnevaluated_holds_complex : rubi04_03_12Rule002PowerOfCotOfQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_12Rule002PowerOfCotOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.3.12 #7: rewriting as the same integral. -/
theorem rubi04_03_12Rule009LinearPowerTimesPowerOfTanOfQuadraticUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_12Rule009LinearPowerTimesPowerOfTanOfQuadraticUnevaluated.conditions
      rubi04_03_12Rule009LinearPowerTimesPowerOfTanOfQuadraticUnevaluated.body rubi04_03_12Rule009LinearPowerTimesPowerOfTanOfQuadraticUnevaluated.result
      rubi04_03_12Rule009LinearPowerTimesPowerOfTanOfQuadraticUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_12Rule009LinearPowerTimesPowerOfTanOfQuadraticUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_03_12Rule009LinearPowerTimesPowerOfTanOfQuadraticUnevaluated_holds_real : rubi04_03_12Rule009LinearPowerTimesPowerOfTanOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_12Rule009LinearPowerTimesPowerOfTanOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_12Rule009LinearPowerTimesPowerOfTanOfQuadraticUnevaluated_holds_complex : rubi04_03_12Rule009LinearPowerTimesPowerOfTanOfQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_12Rule009LinearPowerTimesPowerOfTanOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_03_12Rule010LinearPowerTimesPowerOfCotOfQuadraticUnevaluated_holds_real : rubi04_03_12Rule010LinearPowerTimesPowerOfCotOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_03_12Rule010LinearPowerTimesPowerOfCotOfQuadraticUnevaluated_holds_complex : rubi04_03_12Rule010LinearPowerTimesPowerOfCotOfQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

section

open OSR OSR.Calculus Filter Topology

/-- RUBI 4.3.12 #6 over ℂ: with a = -1 and the other parameters 1 the logarithm of the result jumps
at x = 0, where `sin (a + b x + c x ^ 2)` crosses the negative real axis. -/
theorem rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction_not_holds_complex_integer_exponents : ¬ rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction.Holds .complex := by
  intro rule
  change ReductionHolds FieldInterpretation.complex "x" _ _ _ _ at rule
  let env : String → ℂ := fun s => if s = "a" then -1 else 1
  have im : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hre : Complex.sin (-1) = ((Real.sin (-1) : ℝ) : ℂ) := by push_cast; rfl
  have hs : Real.sin (-1) < 0 := by
    rw [Real.sin_neg]
    linarith [Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])]
  have hu : HasStrictDerivAt (fun v : ℂ => Complex.sin (-1 + v + v ^ 2)) (Complex.cos (-1)) 0 := by
    have h1 : HasStrictDerivAt (fun v : ℂ => -1 + v + v ^ 2) 1 0 := by
      have h := ((hasStrictDerivAt_id (0 : ℂ)).const_add (-1)).add
        ((hasStrictDerivAt_id (0 : ℂ)).pow 2)
      exact h.congr_deriv (by simp)
    simpa using h1.csin
  have hcos : Complex.cos (-1) ≠ 0 := by
    have : Complex.cos (-1) = ((Real.cos (-1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Real.cos_neg]
    exact_mod_cast (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).ne'
  have h0 : Complex.sin (-1) ≠ 0 := by rw [hre]; exact_mod_cast hs.ne
  have hc := ((rule env (by
    norm_num [rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction, Condition.Holds, Defined, eval, FieldInterpretation.complex, env]) 0 (by
      filter_upwards [hu.hasDerivAt.continuousAt.eventually_ne (y := 0) (by
        show Complex.sin (-1 + 0 + 0 ^ 2) ≠ 0
        rw [show (-1 + 0 + 0 ^ 2 : ℂ) = -1 by ring]; exact h0)] with w hw
      simpa [rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction, Defined, eval, FieldInterpretation.complex, env, im, i2]
        using hw)).2 (fun _ x => Complex.cot (-1) * x) (by
      intro i hi
      simp only [rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction, List.mem_singleton] at hi
      subst hi
      simpa [eval, FieldInterpretation.complex, env, im, i2] using
        (hasDerivAt_id (0 : ℂ)).const_mul (Complex.cot (-1)))).2.continuousAt
  refine Section01_01_01_01.not_continuousAt_log_of_neg_real_value hu hcos ?_ ?_ ?_
  · show (Complex.sin (-1 + 0 + 0 ^ 2)).re < 0
    rw [show (-1 + 0 + 0 ^ 2 : ℂ) = -1 by ring, hre]; exact hs
  · show (Complex.sin (-1 + 0 + 0 ^ 2)).im = 0
    rw [show (-1 + 0 + 0 ^ 2 : ℂ) = -1 by ring, hre]; rfl
  · have h3 : ContinuousAt (fun v : ℂ => 2⁻¹ * (Complex.cot (-1) * v)) 0 := by fun_prop
    have h4 := (hc.sub h3).const_mul 2
    refine h4.congr (Eventually.of_forall fun v => ?_)
    norm_num [rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, env, im, i2]
    ring

end

end OSR.Rubi
