module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules001To021
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Secant
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TwoIntegralExpansion
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus
set_option maxHeartbeats 170000

theorem rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.body (rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.integrals[0]!).2 (rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.conditions[0]! ∈ rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion])
  clear guards
  norm_num [rubi04_05_01_01Rule011OneOverSqrtOfLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at g0 hw ⊢
  generalize Real.sin (env "c" + env "d" * w) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (a + b * s) ^ 2 = a + b * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (a + b * s) = u at *
  have ha : a ≠ 0 := by
    intro hz
    subst a
    simp_all
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)

end

section
open OSR OSR.Calculus

def rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_01_01Rule010PowerOfLinearInCscReduction with
  id := rubi04_05_01_01Rule010PowerOfLinearInCscReduction.id ++ "Nondegenerate"
  conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.var "n") (.int 1)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule010PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_05_01_01Rule010PowerOfLinearInCscReduction.conditions[0]! ∈ rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction,rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_01Rule010PowerOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_01_01Rule010PowerOfLinearInCscReduction.conditions[1]! ∈ rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction,rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_01Rule010PowerOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hf := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction,rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have bnd : 1<n := by rw [en] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_05_01_01Rule010PowerOfLinearInCscReduction.body) :
      Real.sin (env "c"+env "d"*v) ≠ 0 ∧ (n<0 → (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*v)) ≠ 0) := by
    norm_num [rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule010PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact src
  have pair := point t source.self_of_nhds
  have nzExp : env "n"+(-1) ≠ 0 := by rw [en]; exact_mod_cast (show n+(-1)≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_01_01Rule010PowerOfLinearInCscReduction,rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule010PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule010PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_01_01Rule010PowerOfLinearInCscReduction.integrals[0]! ∈ rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction,rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule010PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase pair.1
    have u := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") pair.1).const_add (env "a")
    have powU := (hasDerivAt_zpow (n+(-2)) (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((co.const_mul (-(env "b")^2)).mul powU).mul_const (((env "d")*((env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "a")*((env "n")+(-1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      by_cases boundary : n=2
      · subst n
        norm_num at en
        norm_num [en,Int.reduceNeg,RealFunctions.csc,Real.cot_eq_cos_div_sin] 
        have sn := pair.1
        have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
        field_simp
        ring_nf at *
      push_cast
      have step2 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (n+(-3)) (fun h => False.elim (by omega))
      rw [show (n+(-3))+1=(n+(-2)) by omega] at step2
      have step3 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show (n+(-2))+1=(n+(-1)) by omega] at step3
      have step4 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show (n+(-1))+1=n by omega] at step4
      rw [show (n+(-2))-1=(n+(-3)) by omega]
      simp only [step4,step3,step2]
      rw [←en,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,one_div]
      have sn := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      field_simp
      ring_nf at *
      grind

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_05_01_01Rule008SquareOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_01Rule008SquareOfLinearInCscReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_01Rule008SquareOfLinearInCscReduction.conditions rubi04_05_01_01Rule008SquareOfLinearInCscReduction.body rubi04_05_01_01Rule008SquareOfLinearInCscReduction.result rubi04_05_01_01Rule008SquareOfLinearInCscReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> tauto
  · simp only [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul ((env "a" ^ 2))).add (hΦ1.const_mul ((2 : ℝ) * env "a" * env "b"))).add (hΦ2.const_mul ((env "b" ^ 2))))
    convert hD using 1
    · funext v
      simp [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals ring1
    · simp [rubi04_05_01_01Rule008SquareOfLinearInCscReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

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

/-- 4.5.1.1 #10: lowering `n` by 2. -/
theorem rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.body
      rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.result rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hl1, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (c + d * v)) hb2n.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (c + d * t)) n = V
  have hsc := cscr (c + d * t) hb1.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : n + -1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hb20 hl1
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hb20 hl1
    grind

theorem rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_01Rule010PowerOfLinearInCscReduction_holds_complex : rubi04_05_01_01Rule010PowerOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction, rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_01Rule010PowerOfLinearInCscReduction_holds_real : rubi04_05_01_01Rule010PowerOfLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction, rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_01Rule010PowerOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_01Rule010PowerOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule010PowerOfLinearInCscReduction, rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule010PowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents
