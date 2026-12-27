module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules001To021
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_01_01Rule020PowerOfLinearInCscReduction with
  id := rubi04_05_01_01Rule020PowerOfLinearInCscReduction.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "a") (.int 0), .ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule020PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_05_01_01Rule020PowerOfLinearInCscReduction.conditions[0]! ∈ rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_01_01Rule020PowerOfLinearInCscReduction.conditions[1]! ∈ rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hscale := gs _ (show (.ne (.var "a") (.int 0)) ∈ rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hscale
  have hf := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have bnd : n< -1 := by rw [en] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_05_01_01Rule020PowerOfLinearInCscReduction.body) :
      Real.sin (env "c"+env "d"*v) ≠ 0 ∧ (n<0 → (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*v)) ≠ 0) := by
    norm_num [rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule020PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact src
  have pair := point t source.self_of_nhds
  have nzExp : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule020PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule020PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_01_01Rule020PowerOfLinearInCscReduction.integrals[0]! ∈ rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction,rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule020PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase pair.1
    have u := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") pair.1).const_add (env "a")
    have powU := (hasDerivAt_zpow (n+(1)) (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (Or.inl (pair.2 (by omega)))).comp t u
    have explicit := (((co.const_mul ((env "b")^2)).mul powU).mul_const (((env "a")*(env "d")*((env "n")+1)*((env "a")^2+ -(env "b")^2))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "a")*((env "n")+1)*((env "a")^2+ -(env "b")^2))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have step5 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) n (fun h => pair.2 (by omega))
      rw [show (n+(1))-1=n by omega]
      simp only [step5]
      rw [←en,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,one_div]
      have sn := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.1.1 #20: rewriting as the same integral. -/
theorem rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated.conditions
      rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated.body rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated.result
      rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated_holds_real : rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated_holds_complex : rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_01Rule021PowerOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_01_01Rule010PowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_01Rule012PowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_01Rule017PowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_01Rule020PowerOfLinearInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.1 #20: raising `n` by 1. -/
theorem rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.body
      rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.result rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hl1, -, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (c + d * v)) hb2p.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (c + d * t)) n = V
  have hsc := cscr (c + d * t) hb1.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hg1 hb20 hl1
  grind

theorem rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_01Rule020PowerOfLinearInCscReduction_holds_complex : rubi04_05_01_01Rule020PowerOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction, rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_01Rule020PowerOfLinearInCscReduction_holds_real : rubi04_05_01_01Rule020PowerOfLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction, rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_01Rule020PowerOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_01Rule020PowerOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction, rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule020PowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents
