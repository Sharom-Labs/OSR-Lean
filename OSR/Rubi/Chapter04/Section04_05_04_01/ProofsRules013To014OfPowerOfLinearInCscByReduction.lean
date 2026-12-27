module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedRules001To027
public import OSR.Toolkit.IntegerExponents
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate : CalculusRule := { rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction with
  id := rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.id ++ "Nondegenerate"
  conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

theorem rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have bound0 := gs _ (show rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions[0]! ∈ rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.conditions[1]! ∈ rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have bnd : m ≤ -1 := by
    rw [em] at bound1
    by_contra! h
    have hm0 : (0:ℝ) ≤ m := by exact_mod_cast (show (0:ℤ) ≤ m by omega)
    linarith
  have point (v:ℝ) (hw : Defined .real (Function.update env "x" v) rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.body) :
      Real.sin ((env "e")+(env "f")*v) ≠ 0 ∧ (m<0 → ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*v)) ≠ 0) := by
    norm_num [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hw
    tauto
  have H := point t source.self_of_nhds
  have expNZ : 2*env "m"+1 ≠ 0 := by rw [em]; exact_mod_cast (show 2*m+1≠0 by omega)
  have ha : env "a" ≠ 0 := by
    intro h
    have B0 : env "b" = 0 := by rw [h] at bound0; nlinarith [bound0]
    have bn := H.2 (by omega)
    simp [h,B0] at bn
  have hb : env "b" ≠ 0 := by intro h; rw [h] at bound0; exact ha (by nlinarith)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.integrals[0]! ∈ rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals by simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
    norm_num [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate,rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase H.1
    have bin := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") H.1).const_add (env "a")
    have power := (hasDerivAt_zpow m ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) (Or.inl (H.2 (by omega)))).comp t bin
    have D := (((co.const_mul ((-(env "a")*((env "A")+(env "C"))))).mul power).mul_const ((((env "a")*(env "f")*(2*(env "m")+1)))⁻¹)).add (slope.const_mul ((((env "a")*(env "b")*(2*(env "m")+1)))⁻¹))
    convert D using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      have st2 := Toolkit.zpow_succ_eq_mul ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) (m+(-1)) (fun h => H.2 (by omega))
      rw [show (m+(-1))+1=m by omega] at st2
      have st3 := Toolkit.zpow_succ_eq_mul ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) m (fun h => H.2 (by omega))
      simp only [sub_eq_add_neg] at *
      simp only [st3,st2]
      rw [←em,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,one_div]
      have sn := H.1
      have circle := Real.sin_sq_add_cos_sq ((env "e")+(env "f")*t)
      field_simp [expNZ,hf,hb,ha,sn]
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_04_01Rule007CscPowerTimesQuadraticInCscExpansion
  _root_.OSR.Rubi.rubi04_05_04_01Rule001PowerOfLinearInCscTimesQuadraticInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_01Rule016PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule002PowerOfLinearInCscTimesQuadraticBinomialInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_01Rule003CscPowerTimesQuadraticBinomialInCscClosedForm
  _root_.OSR.Rubi.rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule005CscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule015PowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule006CscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule020PowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_01Rule021PowerOfLinearInCscTimesQuadraticBinomialInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.4.1 #13: raising `m` by 1. -/
theorem rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions
      rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body
      rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.result rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hx : ¬2 * m + 1 = 0 := ord2.2.2.1 _ hcs.2.1
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, -, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind
  · field_simp
    subst hw1 hz2
    clear hn1 hg1 hg2 hg3 hb20
    grind

theorem rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real : rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_exponents_ne_zero_of_order

theorem rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_exponents_ne_zero_of_order

theorem rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex : rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_off_all_cuts

/-- 4.5.4.1 #14: rewriting as another integral. -/
theorem rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.conditions
      rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.body
      rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.result rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hk1, hn3, hn1, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real : rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_off_all_cuts : rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsOffAllCuts .complex :=
  rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_off_all_cuts

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.5.4.1 #14 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.conditions rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.body rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.result rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.integrals) :
    ReductionHolds I "x" (rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.conditions ++ []) rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.body rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.result
      rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction] at hc h0
  clear hF h
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_csc_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0]

theorem rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.Holds .real :=
  rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real

theorem rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex_integer_exponents : rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction.Holds .complex :=
  rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_05_04_01Rule014PowerOfLinearInCscTimesQuadraticInCscReduction_holds_off_all_cuts

end

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule013PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents
