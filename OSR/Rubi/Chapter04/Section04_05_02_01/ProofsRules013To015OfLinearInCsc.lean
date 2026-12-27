module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules002To046
public import OSR.Toolkit.CosecantReduction
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_05.Lemmas
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Secant
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 500000

theorem Section04_05_02_01.reductionHolds_of_one_mul_second_integral {cs : List Condition} (F H₁ H₂ K : Expr)
    (h : ReductionHolds FieldInterpretation.real "x" cs F
      (.app2 .add (.app2 .mul K (.var "osrIntegral1")) (.app2 .mul (.int 1) (.var "osrIntegral2")))
      [("osrIntegral1",H₁),("osrIntegral2",H₂)]) :
    ReductionHolds FieldInterpretation.real "x" cs F
      (.app2 .add (.app2 .mul K (.var "osrIntegral1")) (.var "osrIntegral2"))
      [("osrIntegral1",H₁),("osrIntegral2",H₂)] := by
  intro env guards t source
  obtain ⟨hi,hp⟩ := h env guards t source
  refine ⟨hi, fun Φ hΦ => ?_⟩
  obtain ⟨near,deriv⟩ := hp Φ hΦ
  refine ⟨?_,?_⟩
  · simpa only [Defined, true_and] using near
  · simpa only [eval, Int.cast_one, one_mul] using deriv

theorem rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.Holds .real := by
  apply Section04_05_02_01.reductionHolds_of_one_mul_second_integral rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.body (rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.integrals[0]!).2 (rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.result)
  apply Toolkit.holds_real_const_mul_integral_add_const_mul_integral rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.body (rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.integrals[0]!).2 (rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.result) (.int 1) (by decide) (by decide)
  intro env guards t source
  have g1 := guards _ (show rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.conditions[0]! ∈ rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.conditions by simp [rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion])
  have g2 := guards _ (show rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.conditions[1]! ∈ rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.conditions by simp [rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion])
  clear guards
  have hn : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * (Real.sin (env "e" + env "f"*w))⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion, Defined, eval, FieldInterpretation.real,RealFunctions.csc] at hw
    tauto
  have hw := source.self_of_nhds
  clear source
  norm_num [rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion, rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc, _root_.OSR.Toolkit.conditionFNonzeroOrASineEPlusBNonzero] at g1 g2 hw ⊢
  try casesm* _ ∧ _
  have hp := Section04_05.linear_csc_pos_of_eventually_nonneg g1 g2 (by assumption) hn
  clear hn
  generalize Real.sin (env "e" + env "f"*t) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  have hu := Real.sqrt_ne_zero'.2 hp
  have su := Real.sq_sqrt hp.le
  generalize Real.sqrt (a + b*s) = u at *
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction with
  id := rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.gt (.var "m") (.int 1)), (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m")))] ++ [.ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

theorem rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have bound0 := gs _ (show rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.conditions[0]! ∈ rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.conditions[1]! ∈ rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have bound2 := gs _ (show rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.conditions[2]! ∈ rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound2
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have bnd : 1 < m := by rw [em] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (hw : Defined .real (Function.update env "x" v) rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.body) :
      Real.sin ((env "e")+(env "f")*v) ≠ 0 ∧ (m<0 → ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*v)) ≠ 0) := by
    norm_num [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hw
    tauto
  have H := point t source.self_of_nhds
  have hmNZ : env "m" ≠ 0 := by rw [em]; exact_mod_cast (show m≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.integrals[0]! ∈ rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate,rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase H.1
    have bin := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") H.1).const_add (env "a")
    have power := Toolkit.hasDerivAt_zpow_succ bin (m+(-2)) (fun h => False.elim (by omega))
    rw [show m+(-2)+1=m+(-1) by omega] at power
    have D := (((co.const_mul ((-(env "b")*(env "d")))).mul power).mul_const ((((env "f")*(env "m")))⁻¹)).add (slope.const_mul (((env "m"))⁻¹))
    convert D using 1
    · funext y
      dsimp [Function.comp]
      ring
    · push_cast
      have st1 := Toolkit.zpow_succ_eq_mul ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) (m+(-2)) (fun h => False.elim (by omega))
      rw [show (m+(-2))+1=(m+(-1)) by omega] at st1
      have st2 := Toolkit.zpow_succ_eq_mul ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) (m+(-1)) (fun h => False.elim (by omega))
      rw [show (m+(-1))+1=m by omega] at st2
      simp only [st2,st1]
      rw [←em,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,one_div]
      have sn := H.1
      have circle := Real.sin_sq_add_cos_sq ((env "e")+(env "f")*t)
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

theorem rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.conditions rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.body rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.result rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> tauto
  · simp only [rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi04_05_02_01Rule013SqrtOfLinearInCscTimesLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)) ?_
    first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | (rw [Real.sin_add (env "c")] <;> ring1)
      | (rw [Real.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_02_01Rule016PowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_02_01Rule020PowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_02_01Rule021PowerOfLinearInCscTimesLinearInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.2.1 #15: lowering `m` by 1. -/
theorem rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions
      rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.body
      rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.result rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hl1, he1, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2m.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hn2 hg1 hb20 hl1
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hn2 hg1 hb20 hl1
    grind

theorem rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real : rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_complex : rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.conditions rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.body rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.result rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H2, H5⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H5 hn3 (L.fn.csc_ne _ H8)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨⟨⟨H10, H9⟩, (L.root_ne_zero H9 hn5)⟩, ⟨H10, H10⟩, ⟨H10, H9⟩, (L.root_ne_zero H9 hn5)⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 hn5)
  have hs1 := L.root_sq _ H9
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion_holds_real : rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion_holds_complex : rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_01Rule014SqrtOfLinearInCscTimesLinearInCscExpansion_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction_holds_complex : rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction_holds_real : rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction_holds_real_integer_exponents : rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_02_01Rule015PowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real_integer_exponents
