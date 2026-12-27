module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RuleApplicability
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem Section04_01_05.linear_cos_sin_eq_cos_mul_linear_tan (a b z : ℝ) (hc : Real.cos z≠0) :
    a*Real.cos z+b*Real.sin z = Real.cos z*(a+b*Real.tan z) := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp

/-- The native complex chart with a nonzero cosine and mutually opposite integer orders.
The phase need only have a value at the derivative point. -/
theorem rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting_result_hasDerivAt_integrand_complex (a b : ℂ) (z Φ : ℂ → ℂ) (t : ℂ) (n : ℤ)
    (hc : Complex.cos (z t)≠0)
    (d : HasDerivAt Φ ((a+b*Complex.tan (z t))^n) t) :
    HasDerivAt Φ ((Complex.cos (z t))^(-n)*(a*Complex.cos (z t)+b*Complex.sin (z t))^n) t := by
  have eq : a*Complex.cos (z t)+b*Complex.sin (z t)=Complex.cos (z t)*(a+b*Complex.tan (z t)) := by
    change _=Complex.cos (z t)*(a+b*(Complex.sin (z t)/Complex.cos (z t)))
    field_simp
  rw [eq,mul_zpow,zpow_neg,←mul_assoc,inv_mul_cancel₀ (zpow_ne_zero _ hc),one_mul]
  exact d

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate : CalculusRule := { rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting with id := rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting.id ++ "Nondegenerate",conditions := [(.eq (.app2 .add (.var "m") (.var "n")) (.int 0)), (.int (.var "n")), (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0))] ++ [(.or (.gt (.var "n") (.int 0)) (.or (.gt (.int 0) (.var "n")) (.eq (.var "d") (.int 0)))), (.or (.gt (.var "n") (.int 0)) (.or (.gt (.int 0) (.var "n")) (.ne (.app1 .cos (.var "c")) (.int 0)))), (.or (.gt (.var "n") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0)))), (.or (.gt (.var "n") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.ne (.app1 .cos (.var "c")) (.int 0))))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate.Holds .real := by
  intro env gs t source
  have g := gs _ (show rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting.conditions[0]! ∈ rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate.conditions by simp [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate])
  norm_num [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real] at g
  have g0 := gs _ (show (.or (.gt (.var "n") (.int 0)) (.or (.gt (.int 0) (.var "n")) (.eq (.var "d") (.int 0)))) ∈ rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate.conditions by simp [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at g0
  have g1 := gs _ (show (.or (.gt (.var "n") (.int 0)) (.or (.gt (.int 0) (.var "n")) (.ne (.app1 .cos (.var "c")) (.int 0)))) ∈ rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate.conditions by simp [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at g1
  have g2 := gs _ (show (.or (.gt (.var "n") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0)))) ∈ rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate.conditions by simp [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at g2
  have g3 := gs _ (show (.or (.gt (.var "n") (.int 0)) (.or (.eq (.var "b") (.int 0)) (.ne (.app1 .cos (.var "c")) (.int 0)))) ∈ rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate.conditions by simp [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at g3

  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,Defined,eval,FieldInterpretation.real,hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,Defined,eval,FieldInterpretation.real,hn] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have en := (intValue?_eq_some_iff _ _).1 hn
  have mn : m = -n := by apply Int.cast_inj (α := ℝ) |>.mp; push_cast;linarith
  rw [en] at g0 g1 g2 g3
  norm_cast at g0 g1 g2 g3
  subst m
  have pc (z:ℝ)
      (hs:Defined FieldInterpretation.real (Function.update env "x" z) rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting.body) :
      Real.cos (env "c"+env "d"*z)≠0 := by
    norm_num [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,Defined,eval,FieldInterpretation.real,hn,hm] at hs
    by_cases h : env "d"=0
    · by_cases hc : Real.cos (env "c")≠0
      · simpa [h] using hc
      · simp [h] at *
        by_contra!
        by_cases k : 0<n
        · grind
        · have nb : env "b"=0 := by grind
          have neg : n<0 := by grind
          grind
    · by_cases k : 0<n
      · grind
      · have hb : env "b"=0 := by grind
        have nn : n<0 := by grind
        intro hz
        simp [hz,hb,nn] at hs
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have hc := pc z hz
    have eq := Section04_01_05.linear_cos_sin_eq_cos_mul_linear_tan (env "a") (env "b") _ hc
    norm_num [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,Defined,eval,FieldInterpretation.real,hn,hm,hc] at hz ⊢
    intro neg h
    exact hz neg (by rw [eq,h,mul_zero])
  · filter_upwards with z
    simp [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,Defined]
  · have d := slopes _ (show rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting.integrals[0]! ∈ rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate.integrals by simp [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate])
    norm_num [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm] at d ⊢
    have hc := pc t source.self_of_nhds
    have eq := Section04_01_05.linear_cos_sin_eq_cos_mul_linear_tan (env "a") (env "b") _ hc
    rw [eq,mul_zpow,←mul_assoc,inv_mul_cancel₀ (zpow_ne_zero _ hc),one_mul]
    exact d

theorem rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "c" then 0 else if s = "d" then 0 else if s = "m" then 1 else if s = "n" then -1 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · filter_upwards with z
    norm_num [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]
  · norm_num [rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewritingNondegenerate,rubi04_01_05Rule016CosPowerTimesPowerOfLinearInCosAndSinRewriting,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero]

end

/-! Substitutions whose integrand is a monomial in two functions -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction.conditions rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction.body rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction.result rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = -n := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := I.cos (c + d * x)) (e := n) (r := (P.pow (I.cos (c + d * x)) (-n))⁻¹)
      (-1) 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + -1) (r :=
      P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := I.cos (c + d * x)) (e := n + -1) (r := (P.pow (I.cos (c + d * x))
      (-n))⁻¹ * (I.cos (c + d * x))⁻¹) (-1) (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := n + 1) (r := P.pow
      (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := I.cos (c + d * x)) (e := n + 1) (r := (P.pow (I.cos (c + d * x))
      (-n))⁻¹ * I.cos (c + d * x)) (-1) 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : n ≠ 0 := fun h => H2 (by linear_combination -1 * h)
  have hx1 : P.pow (I.cos (c + d * x)) (-n) ≠ 0 := (L.pow_ne H5)
  have hn2 : 2 * a * d * n * (P.pow (I.cos (c + d * x)) (-n))⁻¹ ≠ 0 := by
    rw [show 2 * a * d * n * (P.pow (I.cos (c + d * x)) (-n))⁻¹ = (2 * a * d * n) / (P.pow (I.cos
        (c + d * x)) (-n)) by
        (generalize P.pow (I.cos (c + d * x)) (-n) = X3 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)) (hn1))
        ((L.pow_ne H5))
  refine ⟨⟨hp4.1, hp5.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H5))) ((L.pow.ne_zero _ _ H5))⟩, ⟨⟨H6,
      hp1.1, hn2⟩, mul_ne_zero (by norm_num) (H3)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) n * P.pow (I.cos
      (c + d * x)) (-n) * I.cos (c + d * x))) / (2 * a * (a * I.cos (c + d * x) + b * I.sin
      (c + d * x)))) hq2 ?_
  have hx2 : I.cos (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.cos (c + d * x) = X1 at *
  generalize I.sin (c + d * x) = X2 at *
  generalize P.pow X1 (-n) = X3 at *
  generalize P.pow (a * X1 + b * X2) n = X4 at *
  generalize eD1 : a * X1 + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction_holds_complex : rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting.conditions rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting.body rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting.result rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨H7, H8⟩ := hF
  have hz1 : I.sin (c + d * x) ^ (-k1) = (I.sin (c + d * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow.ne_zero _ _ H7) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (c + d * x)) (e := -(k1 : 𝕜)) (r := (I.sin (c + d * x) ^ k1)⁻¹)
      (-k1) (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := a * I.cos (c + d * x) + b * I.sin (c + d * x)) (e := (k1 : 𝕜)) (r :=
      (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  have hx1 : I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn1 : b + a * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹) ≠ 0 := by
    rw [show b + a * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹) = ((a * I.cos
        (c + d * x) + b * I.sin (c + d * x))) / (I.sin (c + d * x)) by
        (generalize I.cos (c + d * x) = X2 at *; generalize I.sin
          (c + d * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero ((L.pow.ne_zero _ _ H8)) ((L.pow.ne_zero _ _ H7))
  have hp3 := L.pow_eq_of_zpow_eq (v := b + a * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹)) (e := (k1 : 𝕜))
      (r := (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ k1 * (I.sin (c + d * x) ^ k1)⁻¹) k1
      (hn1)
      (by push_cast; ring) (by
      rw [show b + a * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹) = (a * I.cos
          (c + d * x) + b * I.sin (c + d * x)) * I.sin (c + d * x) ^ (-1 : ℤ) by
          (generalize I.cos (c + d * x) = X2 at *; generalize I.sin
            (c + d * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin (c + d * x)),
            show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨(L.fn.cot_of _ (L.pow.ne_zero _ _ H7)), hp3.1⟩, ?_⟩
  ring

theorem rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting_holds_real : rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting.HoldsForAllExponents .real := rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting_holds_complex : rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_05Rule015SinPowerTimesPowerOfLinearInCosAndSinRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
