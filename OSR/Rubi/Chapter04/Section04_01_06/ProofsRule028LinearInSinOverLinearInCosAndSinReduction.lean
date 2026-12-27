module

public import OSR.Rubi.Chapter04.Section04_01_06.Lemmas
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
import OSR.FractionalPower.Semantics
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.UndefinedResults

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology

theorem Section04_01_06.eventually_ne_zero_of_continuousAt {f : ℂ → ℂ} {t : ℂ} (hc : ContinuousAt f t) (h : f t ≠ 0) :
    ∀ᶠ w in 𝓝 t, f w ≠ 0 := hc.eventually_ne h

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology

theorem Section04_01_06.ne_zero_of_re_ne_zero (x : ℂ) (h : x.re ≠ 0) : x ≠ 0 := by
  intro hz
  exact h (by simp [hz])

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate : CalculusRule :=
  { rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction with
    id := rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "C"))) (.int 0)] ++ [Section04_01_06.conditionEIsNonzero,Section04_01_06.conditionBTimesUpperCIsZero] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

/-- A zero logarithm coefficient still requires a positive argument in the real interpreter. -/
theorem rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate_not_holds_real_integer_exponents : ¬ rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate.Holds .real := by
  apply Toolkit.not_holds_real_of_antiderivRec_result_undefined rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate rfl Section04_01_06.sampleWithANegativeTwo 0
  · intro j hj
    simp only [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction,List.mem_singleton] at hj
    subst j
    rfl
  · norm_num [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction,Section04_01_06.conditionEIsNonzero,Section04_01_06.conditionBTimesUpperCIsZero, Section04_01_06.sampleWithANegativeTwo, Condition.Holds, Defined, eval, FieldInterpretation.real]
  · filter_upwards with w
    have hc := Real.cos_le_one w
    have nz : -2 + Real.cos w ≠ 0 := by linarith
    norm_num [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction,Section04_01_06.conditionEIsNonzero,Section04_01_06.conditionBTimesUpperCIsZero, Section04_01_06.sampleWithANegativeTwo, Condition.Holds, Defined, eval, FieldInterpretation.real,nz]
  · intro Φ
    norm_num [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction,Section04_01_06.conditionEIsNonzero,Section04_01_06.conditionBTimesUpperCIsZero, Section04_01_06.sampleWithANegativeTwo, Condition.Holds, Defined, eval, FieldInterpretation.real,assignmentWithIntegralValues]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate.Holds .complex := by
  intro env guards t source
  have g0 := guards _ (show rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction.conditions[0]! ∈ rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate.conditions by simp [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction])
  have he := guards Section04_01_06.conditionEIsNonzero (by simp [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate])
  have hg := guards Section04_01_06.conditionBTimesUpperCIsZero (by simp [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate])
  normalise [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction,Section04_01_06.conditionCTimesUpperBEqualsBTimesUpperC,Section04_01_06.conditionBTimesUpperCIsZero,Section04_01_06.conditionEIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.complex,_root_.OSR.Toolkit.sumExpression,_root_.OSR.Toolkit.productExpression,_root_.OSR.Toolkit.variableExpression] at g0 he hg
  have product : env "b"*env "C" = 0 := mul_eq_zero.mpr hg
  let D (z : ℂ) := env "a"+env "b"*Complex.cos (env "d"+env "e"*z)+env "c"*Complex.sin (env "d"+env "e"*z)
  let N := env "b"^2+env "c"^2
  let P := env "c"*env "C"
  let K := (env "A"*N - env "a"*P)*N⁻¹
  have dom : ∀ᶠ z in 𝓝 t, D z ≠ 0 := by
    filter_upwards [source] with z hz
    normalise [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction,Section04_01_06.conditionCTimesUpperBEqualsBTimesUpperC,Section04_01_06.conditionBTimesUpperCIsZero,Section04_01_06.conditionEIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.complex,_root_.OSR.Toolkit.sumExpression,_root_.OSR.Toolkit.productExpression,_root_.OSR.Toolkit.variableExpression,D] at hz ⊢
    exact hz
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro i hi
    simp only [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction,List.mem_singleton] at hi
    subst i
    filter_upwards [dom] with z hz
    normalise [Defined,eval,FieldInterpretation.complex,D] at hz ⊢
    exact hz
  · filter_upwards [dom] with z hz
    normalise [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction,Section04_01_06.conditionCTimesUpperBEqualsBTimesUpperC,Section04_01_06.conditionBTimesUpperCIsZero,Section04_01_06.conditionEIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.complex,_root_.OSR.Toolkit.sumExpression,_root_.OSR.Toolkit.productExpression,_root_.OSR.Toolkit.variableExpression,assignmentWithIntegralValues,D,g0,he] at hz ⊢
    exact hz
  · have prim := slopes ("I1",rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction.integrals[0]!.2) (by simp [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction])
    normalise [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction,Section04_01_06.conditionCTimesUpperBEqualsBTimesUpperC,Section04_01_06.conditionBTimesUpperCIsZero,Section04_01_06.conditionEIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.complex,_root_.OSR.Toolkit.sumExpression,_root_.OSR.Toolkit.productExpression,_root_.OSR.Toolkit.variableExpression] at prim
    have du := (((((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")).const_mul P).mul_const (env "e"*N)⁻¹)
    have deriv := du.add (prim.const_mul K)
    have hD := dom.self_of_nhds
    normalise [rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReductionNondegenerate,rubi04_01_06Rule028LinearInSinOverLinearInCosAndSinReduction,Section04_01_06.conditionCTimesUpperBEqualsBTimesUpperC,Section04_01_06.conditionBTimesUpperCIsZero,Section04_01_06.conditionEIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.complex,_root_.OSR.Toolkit.sumExpression,_root_.OSR.Toolkit.productExpression,_root_.OSR.Toolkit.variableExpression,assignmentWithIntegralValues, hg]
    convert deriv using 1
    · funext z
      normalise [K,P,N,Pi.add_apply,product,mul_inv_rev,neg_mul]
      ring
      simp
    · dsimp [K,P,N,D] at *
      generalize hc : Complex.cos (env "d"+env "e"*t) = C at *
      generalize hs : Complex.sin (env "d"+env "e"*t) = S at *
      generalize hd : env "a"+env "b"*C+env "c"*S = Q at hD ⊢
      generalize hn : env "b"^2+env "c"^2 = NN at g0 ⊢
      field_simp [g0,he,hD]
      grobner

end

end OSR.Rubi
