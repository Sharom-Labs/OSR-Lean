module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedRules001To027
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Secant
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TwoIntegralExpansion
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate : CalculusRule := { rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction with
  id := rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.id ++ "Nondegenerate"
  conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"))] ++ [.ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

theorem rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have bound0 := gs _ (show rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.conditions[0]! ∈ rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.conditions[1]! ∈ rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions by simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "m"+(1:ℝ))=some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have bnd : m ≤ -1 := by
    rw [em] at bound1
    by_contra! h
    have hm0 : (0:ℝ) ≤ m := by exact_mod_cast (show (0:ℤ) ≤ m by omega)
    linarith
  have point (v:ℝ) (hw : Defined .real (Function.update env "x" v) rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.body) :
      Real.sin ((env "e")+(env "f")*v) ≠ 0 ∧ (m<0 → ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*v)) ≠ 0) := by
    norm_num [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hw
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
    simp only [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have h := point v hv
    norm_num [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.integrals[0]! ∈ rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.integrals by simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate])
    norm_num [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate,rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,q0,q1,q2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase H.1
    have bin := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") H.1).const_add (env "a")
    have power := (hasDerivAt_zpow m ((env "a")+(env "b")*RealFunctions.csc ((env "e")+(env "f")*t)) (Or.inl (H.2 (by omega)))).comp t bin
    have D := (((co.const_mul (-(((env "a")*(env "A"))+-((env "b")*(env "B"))+((env "a")*(env "C"))))).mul power).mul_const ((((env "a")*(env "f")*(2*(env "m")+1)))⁻¹)).add (slope.const_mul ((((env "a")*(env "b")*(2*(env "m")+1)))⁻¹))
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

/-- 4.5.4.1 #12: raising `m` by 1. -/
theorem rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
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
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.conditions
      rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.body
      rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.result rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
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
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).add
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

theorem rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real : rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_exponents_ne_zero_of_order

theorem rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_exponents_ne_zero_of_order

theorem rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_complex : rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.conditions rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.body rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.result rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  have H4 := hc
  obtain ⟨H5, H6, H7⟩ := hF
  refine ⟨⟨H6, H6, H6, H7⟩, ⟨H4, H4⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion_holds_real : rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion_holds_complex : rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 300000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

theorem rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.body (rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.integrals[0]!).2 (rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.conditions[0]! ∈ rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion.conditions by simp [rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion, rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion])
  normalise [rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion, rubi04_05_04_01Rule011QuadraticBinomialInCscOverLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at g0 hw ⊢
  solve_linear

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction_holds_complex : rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real : rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReduction, rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate]) (by simp)
    rubi04_05_04_01Rule012PowerOfLinearInCscTimesQuadraticInCscReductionNondegenerate_holds_real_integer_exponents
