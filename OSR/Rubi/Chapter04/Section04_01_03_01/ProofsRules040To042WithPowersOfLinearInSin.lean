module

public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To046
public import OSR.Toolkit.TrigReduction
import Mathlib.Data.String.Basic
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

def rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNondegenerate : CalculusRule :=
  { rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting with
    id := rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting.id ++ "Nondegenerate"
    conditions := [(.gt (Toolkit.variableExpression "b") (Toolkit.integerExpression 0)), (.gt (Toolkit.sumExpression (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "a") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression
    0)), (.eq (Toolkit.variableExpression "A") (Toolkit.variableExpression "B"))] ++ [.gt (.var "d") (.int 0)] }

theorem Section04_01_03_01.sqrt_mul_eq_of_pos_left {d u : ℝ} (hd : 0 < d) (hn : √(d*u) ≠ 0) :
    0 < u ∧ √(d*u) = √d * √u := by
  have pos := (Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hn)))
  exact ⟨pos_of_mul_pos_right pos hd.le, Real.sqrt_mul hd.le _⟩

theorem rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNondegenerate.Holds .real := by
  let R := rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNondegenerate
  intro env guards t source
  have hd : 0 < env "d" := by
    have hg := guards (.gt (.var "d") (.int 0)) (by simp [rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using hg
  have dh := (Real.sqrt_pos.2 hd).ne'
  have near : ∀ᶠ w in 𝓝 t, (0 ≤ env "a"+env "b"*Real.sin (env "e" + env "f" * w) ∧ 0 ≤ env "d"*Real.sin (env "e" + env "f" * w)) ∧
      √(env "a"+env "b"*Real.sin (env "e" + env "f" * w)) ≠ 0 ∧ √(env "d"*Real.sin (env "e" + env "f" * w)) ≠ 0 := by
    filter_upwards [source] with w hw
    simpa [R,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNondegenerate,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,Defined,eval,FieldInterpretation.real] using hw
  have spec : ∀ᶠ w in 𝓝 t, 0 < Real.sin (env "e" + env "f" * w) ∧ √(env "d" * Real.sin (env "e" + env "f" * w)) = √(env "d") * √(Real.sin (env "e" + env "f" * w)) := by
    filter_upwards [near] with w hw
    exact Section04_01_03_01.sqrt_mul_eq_of_pos_left hd hw.2.2
  constructor
  · intro j hj
    simp only [rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNondegenerate,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,List.mem_singleton] at hj
    subst j
    filter_upwards [near,spec] with w hw hs
    norm_num [R,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNondegenerate,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,Defined,eval,FieldInterpretation.real,hs.1.le,Real.sqrt_ne_zero'.2 hs.1]
    tauto
  · intro Φ hp
    have der := hp R.integrals[0]! (by simp [R,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNondegenerate,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting])
    norm_num [R,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNondegenerate,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,eval,FieldInterpretation.real] at der
    constructor
    · filter_upwards [near,spec] with w hw hs
      norm_num [R,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNondegenerate,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hs.1.le]
      exact ⟨hw.1.2,dh,hs.1.ne'⟩
    · have h := der.const_mul (√(env "d"))⁻¹
      apply (h.congr_deriv _).congr_of_eventuallyEq
      · filter_upwards [spec] with w hw
        norm_num [R,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNondegenerate,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,eval,FieldInterpretation.real,assignmentWithIntegralValues,hw.2,Real.sqrt_ne_zero'.2 hw.1]
      · norm_num [R,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingNondegenerate,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,eval,FieldInterpretation.real,spec.self_of_nhds.2]
        ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 300000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.3.1 #42: rewriting as the same integral. -/
theorem rubi04_01_03_01Rule042TwoPowersOfLinearInSinTimesLinearInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule042TwoPowersOfLinearInSinTimesLinearInSinUnevaluated.conditions
      rubi04_01_03_01Rule042TwoPowersOfLinearInSinTimesLinearInSinUnevaluated.body rubi04_01_03_01Rule042TwoPowersOfLinearInSinTimesLinearInSinUnevaluated.result
      rubi04_01_03_01Rule042TwoPowersOfLinearInSinTimesLinearInSinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_01_03_01Rule042TwoPowersOfLinearInSinTimesLinearInSinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_01_03_01Rule042TwoPowersOfLinearInSinTimesLinearInSinUnevaluated_holds_real : rubi04_01_03_01Rule042TwoPowersOfLinearInSinTimesLinearInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule042TwoPowersOfLinearInSinTimesLinearInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_03_01Rule042TwoPowersOfLinearInSinTimesLinearInSinUnevaluated_holds_complex : rubi04_01_03_01Rule042TwoPowersOfLinearInSinTimesLinearInSinUnevaluated.HoldsForAllExponents .complex :=
  rubi04_01_03_01Rule042TwoPowersOfLinearInSinTimesLinearInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules of 1.1.3 and 4.1.3 with one more condition over ℝ -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansion.conditions rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansion.body rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansion.result rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hn1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := fun h => H11 (by
      linear_combination I.root (c + d * I.sin (e + f * x)) 2 * h)
  refine ⟨⟨⟨H10, H9, hn1⟩, ⟨H9, H10⟩, H11⟩, ⟨H8, H8⟩, ?_⟩
  have hn3 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := fun h => H11 (by
      linear_combination I.root (a + b * I.sin (e + f * x)) 2 * h)
  have hs1 := L.root_sq _ H10
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : c = -(d * X1) + X3 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansion_holds_real : rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansion_holds_complex : rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.conditions rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.body rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.result rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H3, H5, H5b, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined a b e f x H5 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) (by linear_combination 1 * h)
  have hn5 : a + b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨⟨H10, H9, (L.root_ne_zero H9 hn5)⟩, ⟨H9, H10⟩, H11⟩, ⟨H8, H8⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 hn5)
  have hn7 : c - d ≠ 0 := fun h => H3 (by linear_combination (c + d) * h)
  have hn8 : c + d ≠ 0 := fun h => H3 (by linear_combination (c - d) * h)
  have hn9 : c ^ 2 - d ^ 2 ≠ 0 := by
    rw [show c ^ 2 - d ^ 2 = (c - d) * (c + d) by ring]
    exact mul_ne_zero (hn7) (hn8)
  have hn10 : c + d * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined c d e f x H5b hn9
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) (by linear_combination 1 * h)
  have hn11 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn10 (by linear_combination h)
  have hx2 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 hn11)
  have hs1 := L.root_sq _ H10
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : c = -(d * X1) + X3 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy_holds_real : rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.HoldsForAllExponents .real := rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy_holds_complex : rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.HoldsForAllExponents .complex := rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy_holds_of_laws InterpretationLaws.complex .complex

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

theorem rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy_holds_real_integer_exponents : rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.body (rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.integrals[0]!).2 (rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.result) (Toolkit.leftFactorOfSecondSummand rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.conditions[0]! ∈ rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.conditions by simp [rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy])
  have g1 := guards _ (show rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.conditions[1]! ∈ rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.conditions by simp [rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy])
  have g3 := guards _ (show rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.conditions[4]! ∈ rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy.conditions by simp [rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy])
  normalise [rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy, rubi04_01_03_01Rule041LinearInSinOverTwoSqrtsOfLinearInSinExpansionSourceCopy, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at g0 g1 g3 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  have sq1 := Real.sq_sqrt (x := (env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

end

end OSR.Rubi
