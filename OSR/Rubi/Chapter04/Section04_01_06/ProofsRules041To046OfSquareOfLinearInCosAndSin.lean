module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
set_option maxHeartbeats 800000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate : CalculusRule :=
  { rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm with
    id := rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "C"))) (.int 0)] ++ [.ne (.var "e") (.int 0)] }

theorem rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate.Holds .complex := by
  apply antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.complex rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm.body rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm.result
  intro env guards t source
  have g0 := guards _ (show rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm.conditions[0]! ∈ rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate.conditions by simp [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate,rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm])
  have g1 := guards _ (show rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm.conditions[1]! ∈ rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate.conditions by simp [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate,rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm])
  have he := guards (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate])
  have hb := source.self_of_nhds
  normalise [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm,rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate,Defined,Condition.Holds,eval,FieldInterpretation.complex] at g0 g1 he hb
  have circle := Complex.sin_sq_add_cos_sq (env "d" + env "e"*t)
  refine ⟨?_,?_,?_⟩
  · normalise [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm,IsDifferentiable,Expr.varList,Defined,eval,FieldInterpretation.complex, g0, he,hb]
  · normalise [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm,Defined,eval,FieldInterpretation.complex,g0,he,hb]
  · normalise [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm,eval,derivativeExpr,FieldInterpretation.complex]
    generalize hs : Complex.sin (env "d"+env "e"*t) = S at hb circle ⊢
    generalize hc : Complex.cos (env "d"+env "e"*t) = C at hb circle ⊢
    generalize hq : env "a"+env "b"*C+env "c"*S = Q at hb ⊢
    generalize hk : env "a"^2 + -env "b"^2 + -env "c"^2 = K at g0 ⊢
    field_simp [g0,hb,he]
    grobner

theorem rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate.Holds .real := by
  apply antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm.body rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm.result
  intro env guards t source
  have g0 := guards _ (show rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm.conditions[0]! ∈ rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate.conditions by simp [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate,rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm])
  have g1 := guards _ (show rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm.conditions[1]! ∈ rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate.conditions by simp [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate,rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm])
  have he := guards (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate])
  have hb := source.self_of_nhds
  normalise [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm,rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate,Defined,Condition.Holds,eval,FieldInterpretation.real] at g0 g1 he hb
  have circle := Real.sin_sq_add_cos_sq (env "d" + env "e"*t)
  refine ⟨?_,?_,?_⟩
  · normalise [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm,IsDifferentiable,Expr.varList,Defined,eval,FieldInterpretation.real, g0, he,hb]
  · normalise [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm,Defined,eval,FieldInterpretation.real,g0,he,hb]
  · normalise [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm,eval,derivativeExpr,FieldInterpretation.real]
    generalize hs : Real.sin (env "d"+env "e"*t) = S at hb circle ⊢
    generalize hc : Real.cos (env "d"+env "e"*t) = C at hb circle ⊢
    generalize hq : env "a"+env "b"*C+env "c"*S = Q at hb ⊢
    generalize hk : env "a"^2 + -env "b"^2 + -env "c"^2 = K at g0 ⊢
    field_simp [g0,hb,he]
    grobner

def rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate : CalculusRule :=
  { rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm with
    id := rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)] ++ [.ne (.var "e") (.int 0)] }

theorem rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate.Holds .complex := by
  apply antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.complex rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm.body rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm.result
  intro env guards t source
  have g0 := guards _ (show rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm.conditions[0]! ∈ rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate.conditions by simp [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate,rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm])
  have g1 := guards _ (show rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm.conditions[1]! ∈ rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate.conditions by simp [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate,rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm])
  have he := guards (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate])
  have hb := source.self_of_nhds
  normalise [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm,rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate,Defined,Condition.Holds,eval,FieldInterpretation.complex] at g0 g1 he hb
  have circle := Complex.sin_sq_add_cos_sq (env "d" + env "e"*t)
  refine ⟨?_,?_,?_⟩
  · normalise [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm,IsDifferentiable,Expr.varList,Defined,eval,FieldInterpretation.complex, g0, he,hb]
  · normalise [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm,Defined,eval,FieldInterpretation.complex,g0,he,hb]
  · normalise [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm,eval,derivativeExpr,FieldInterpretation.complex]
    generalize hs : Complex.sin (env "d"+env "e"*t) = S at hb circle ⊢
    generalize hc : Complex.cos (env "d"+env "e"*t) = C at hb circle ⊢
    generalize hq : env "a"+env "b"*C+env "c"*S = Q at hb ⊢
    generalize hk : env "a"^2 + -env "b"^2 + -env "c"^2 = K at g0 ⊢
    field_simp [g0,hb,he]
    grobner

theorem rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate.Holds .real := by
  apply antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm.body rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm.result
  intro env guards t source
  have g0 := guards _ (show rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm.conditions[0]! ∈ rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate.conditions by simp [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate,rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm])
  have g1 := guards _ (show rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm.conditions[1]! ∈ rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate.conditions by simp [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate,rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm])
  have he := guards (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate])
  have hb := source.self_of_nhds
  normalise [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm,rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate,Defined,Condition.Holds,eval,FieldInterpretation.real] at g0 g1 he hb
  have circle := Real.sin_sq_add_cos_sq (env "d" + env "e"*t)
  refine ⟨?_,?_,?_⟩
  · normalise [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm,IsDifferentiable,Expr.varList,Defined,eval,FieldInterpretation.real, g0, he,hb]
  · normalise [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm,Defined,eval,FieldInterpretation.real,g0,he,hb]
  · normalise [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm,eval,derivativeExpr,FieldInterpretation.real]
    generalize hs : Real.sin (env "d"+env "e"*t) = S at hb circle ⊢
    generalize hc : Real.cos (env "d"+env "e"*t) = C at hb circle ⊢
    generalize hq : env "a"+env "b"*C+env "c"*S = Q at hb ⊢
    generalize hk : env "a"^2 + -env "b"^2 + -env "c"^2 = K at g0 ⊢
    field_simp [g0,hb,he]
    grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_06Rule044LinearInCosAndSinOverSquareOfLinearInCosAndSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule044LinearInCosAndSinOverSquareOfLinearInCosAndSinReduction.conditions rubi04_01_06Rule044LinearInCosAndSinOverSquareOfLinearInCosAndSinReduction.body rubi04_01_06Rule044LinearInCosAndSinOverSquareOfLinearInCosAndSinReduction.result rubi04_01_06Rule044LinearInCosAndSinOverSquareOfLinearInCosAndSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_06Rule044LinearInCosAndSinOverSquareOfLinearInCosAndSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_06Rule044LinearInCosAndSinOverSquareOfLinearInCosAndSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "C" = C, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : a + b * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := fun h => hF
      (by linear_combination (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) * h)
  have hn2 : a + b * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  refine ⟨hn2, ⟨mul_ne_zero (mul_ne_zero (H4) (H1)) (hn2), H1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(A * b ^ 2) - A * c ^ 2 + B * a * b + C * a * c) / ((a + b * I.cos
      (d + e * x) + c * I.sin (d + e * x)) ^ 2 * (a ^ 2 - b ^ 2 - c ^ 2))) (L.fn.cos_sq_eq
      (d + e * x)) ?_
  rw [show a ^ 2 - b ^ 2 - c ^ 2 = a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2 by ring]
  generalize I.cos (d + e * x) = X1 at *
  generalize I.sin (d + e * x) = X2 at *
  generalize eD1 : a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2 = D1 at *
  generalize eD2 : a + b * X1 + c * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_06Rule044LinearInCosAndSinOverSquareOfLinearInCosAndSinReduction_holds_real : rubi04_01_06Rule044LinearInCosAndSinOverSquareOfLinearInCosAndSinReduction.HoldsForAllExponents .real := rubi04_01_06Rule044LinearInCosAndSinOverSquareOfLinearInCosAndSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_06Rule044LinearInCosAndSinOverSquareOfLinearInCosAndSinReduction_holds_complex : rubi04_01_06Rule044LinearInCosAndSinOverSquareOfLinearInCosAndSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_06Rule044LinearInCosAndSinOverSquareOfLinearInCosAndSinReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_06Rule045LinearInSinOverSquareOfLinearInCosAndSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule045LinearInSinOverSquareOfLinearInCosAndSinReduction.conditions rubi04_01_06Rule045LinearInSinOverSquareOfLinearInCosAndSinReduction.body rubi04_01_06Rule045LinearInSinOverSquareOfLinearInCosAndSinReduction.result rubi04_01_06Rule045LinearInSinOverSquareOfLinearInCosAndSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_06Rule045LinearInSinOverSquareOfLinearInCosAndSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_06Rule045LinearInSinOverSquareOfLinearInCosAndSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : a + b * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := fun h => hF
      (by linear_combination (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) * h)
  have hn2 : a + b * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  refine ⟨hn2, ⟨mul_ne_zero (mul_ne_zero (H4) (H1)) (hn2), H1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(A * b ^ 2) - A * c ^ 2 + C * a * c) / ((a + b * I.cos
      (d + e * x) + c * I.sin (d + e * x)) ^ 2 * (a ^ 2 - b ^ 2 - c ^ 2))) (L.fn.cos_sq_eq
      (d + e * x)) ?_
  rw [show a ^ 2 - b ^ 2 - c ^ 2 = a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2 by ring]
  generalize I.cos (d + e * x) = X1 at *
  generalize I.sin (d + e * x) = X2 at *
  generalize eD1 : a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2 = D1 at *
  generalize eD2 : a + b * X1 + c * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_06Rule045LinearInSinOverSquareOfLinearInCosAndSinReduction_holds_real : rubi04_01_06Rule045LinearInSinOverSquareOfLinearInCosAndSinReduction.HoldsForAllExponents .real := rubi04_01_06Rule045LinearInSinOverSquareOfLinearInCosAndSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_06Rule045LinearInSinOverSquareOfLinearInCosAndSinReduction_holds_complex : rubi04_01_06Rule045LinearInSinOverSquareOfLinearInCosAndSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_06Rule045LinearInSinOverSquareOfLinearInCosAndSinReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_06Rule046LinearInCosOverSquareOfLinearInCosAndSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule046LinearInCosOverSquareOfLinearInCosAndSinReduction.conditions rubi04_01_06Rule046LinearInCosOverSquareOfLinearInCosAndSinReduction.body rubi04_01_06Rule046LinearInCosOverSquareOfLinearInCosAndSinReduction.result rubi04_01_06Rule046LinearInCosOverSquareOfLinearInCosAndSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_06Rule046LinearInCosOverSquareOfLinearInCosAndSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_06Rule046LinearInCosOverSquareOfLinearInCosAndSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : a + b * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := fun h => hF
      (by linear_combination (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) * h)
  have hn2 : a + b * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := fun h => hn1
      (by linear_combination h)
  refine ⟨hn2, ⟨mul_ne_zero (mul_ne_zero (H4) (H1)) (hn2), H1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(A * b ^ 2) - A * c ^ 2 + B * a * b) / ((a + b * I.cos
      (d + e * x) + c * I.sin (d + e * x)) ^ 2 * (a ^ 2 - b ^ 2 - c ^ 2))) (L.fn.cos_sq_eq
      (d + e * x)) ?_
  rw [show a ^ 2 - b ^ 2 - c ^ 2 = a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2 by ring]
  generalize I.cos (d + e * x) = X1 at *
  generalize I.sin (d + e * x) = X2 at *
  generalize eD1 : a ^ 2 + -1 * b ^ 2 + -1 * c ^ 2 = D1 at *
  generalize eD2 : a + b * X1 + c * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_06Rule046LinearInCosOverSquareOfLinearInCosAndSinReduction_holds_real : rubi04_01_06Rule046LinearInCosOverSquareOfLinearInCosAndSinReduction.HoldsForAllExponents .real := rubi04_01_06Rule046LinearInCosOverSquareOfLinearInCosAndSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_06Rule046LinearInCosOverSquareOfLinearInCosAndSinReduction_holds_complex : rubi04_01_06Rule046LinearInCosOverSquareOfLinearInCosAndSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_06Rule046LinearInCosOverSquareOfLinearInCosAndSinReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_06Rule041LinearInCosAndSinOverSquareOfLinearInCosAndSinClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule041LinearInCosAndSinOverSquareOfLinearInCosAndSinClosedForm.conditions rubi04_01_06Rule041LinearInCosAndSinOverSquareOfLinearInCosAndSinClosedForm.body rubi04_01_06Rule041LinearInCosAndSinOverSquareOfLinearInCosAndSinClosedForm.result rubi04_01_06Rule041LinearInCosAndSinOverSquareOfLinearInCosAndSinClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_06Rule041LinearInCosAndSinOverSquareOfLinearInCosAndSinClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_06Rule041LinearInCosAndSinOverSquareOfLinearInCosAndSinClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "C" = C, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : -B ≠ 0 := fun h => H2 (by linear_combination -h)
  obtain rfl : b = (-(A * a) + C * c) / -B := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hn2 : A * a * I.cos (d + e * x) + B * a + B * c * I.sin (d + e * x) - C * c * I.cos
      (d + e * x) ≠ 0 := fun h => hF (by
    rw [show (a + (-(A * a) + C * c) / -B * I.cos (d + e * x) + c * I.sin (d + e * x)) ^ 2 =
        (A * a * I.cos (d + e * x) + B * a + B * c * I.sin (d + e * x) - C * c * I.cos
        (d + e * x)) * ((A * a * I.cos (d + e * x) + B * a + B * c * I.sin
        (d + e * x) - C * c * I.cos (d + e * x)) / B ^ 2) by
        (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
          (d + e * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn3 : A ^ 2 * a ^ 2 - 2 * A * C * a * c - B ^ 2 * a ^ 2 + B ^ 2 * c ^ 2 + C ^ 2 * c ^ 2 ≠ 0
      := fun h => H1 (by
    rw [show a ^ 2 + -1 * ((-(A * a) + C * c) / -B) ^ 2 + -1 * c ^ 2 =
        (A ^ 2 * a ^ 2 - 2 * A * C * a * c - B ^ 2 * a ^ 2 + B ^ 2 * c ^ 2 + C ^ 2 * c ^ 2) *
        (-1 / B ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn4 : e * (a ^ 2 + -1 * ((-(A * a) + C * c) / -B) ^ 2 + -1 * c ^ 2) * (a +
      (-(A * a) + C * c) / -B * I.cos (d + e * x) + c * I.sin (d + e * x)) ≠ 0 := by
    rw [show e * (a ^ 2 + -1 * ((-(A * a) + C * c) / -B) ^ 2 + -1 * c ^ 2) * (a +
        (-(A * a) + C * c) / -B * I.cos (d + e * x) + c * I.sin (d + e * x)) = ((-1) * e *
        (A * a * I.cos (d + e * x) + B * a + B * c * I.sin (d + e * x) - C * c * I.cos
        (d + e * x)) * (A ^ 2 * a ^ 2 - 2 * A * C * a * c - B ^ 2 * a ^ 2 + B ^ 2 * c ^ 2 + C ^ 2 *
        c ^ 2)) / (B ^ 3) by
        (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
          (d + e * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn2)) (hn3))
        (pow_ne_zero _ H2)
  refine ⟨hn4, ?_⟩
  refine eq_of_eq_add_mul_sub ((A * B ^ 2) / (A * a * I.cos (d + e * x) + B * a + B * c * I.sin
      (d + e * x) - C * c * I.cos (d + e * x)) ^ 2) (L.fn.cos_sq_eq (d + e * x)) ?_
  have hn5 : a + (-(A * a) + C * c) / -B * I.cos (d + e * x) + c * I.sin (d + e * x) ≠ 0 := by
    rw [show a + (-(A * a) + C * c) / -B * I.cos (d + e * x) + c * I.sin (d + e * x) =
        ((A * a * I.cos (d + e * x) + B * a + B * c * I.sin (d + e * x) - C * c * I.cos
        (d + e * x))) / (B) by
        (generalize I.sin (d + e * x) = X2 at *; generalize I.cos
          (d + e * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (hn2) (H2)
  have hn6 : A * a * I.cos (d + e * x) + B * a + B * c * I.sin (d + e * x) - C * c * I.cos
      (d + e * x) ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.cos (d + e * x) = X1 at *
  generalize I.sin (d + e * x) = X2 at *
  generalize eD1 : a ^ 2 + -1 * ((-(A * a) + C * c) / -B) ^ 2 + -1 * c ^ 2 = D1 at *
  generalize eD2 : a + (-(A * a) + C * c) / -B * X1 + c * X2 = D2 at *
  generalize eD3 : A * a * X1 + B * a + B * c * X2 - C * c * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_01_06Rule041LinearInCosAndSinOverSquareOfLinearInCosAndSinClosedForm_holds_real : rubi04_01_06Rule041LinearInCosAndSinOverSquareOfLinearInCosAndSinClosedForm.HoldsForAllExponents .real := (rubi04_01_06Rule041LinearInCosAndSinOverSquareOfLinearInCosAndSinClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi04_01_06Rule041LinearInCosAndSinOverSquareOfLinearInCosAndSinClosedForm_holds_complex : rubi04_01_06Rule041LinearInCosAndSinOverSquareOfLinearInCosAndSinClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    (rubi04_01_06Rule041LinearInCosAndSinOverSquareOfLinearInCosAndSinClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm_holds_complex_integer_exponents : rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm, rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate]) (by simp)
    rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm_holds_real_integer_exponents : rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedForm, rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate]) (by simp)
    rubi04_01_06Rule042LinearInSinOverSquareOfLinearInCosAndSinClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm_holds_complex_integer_exponents : rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm, rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate]) (by simp)
    rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm_holds_real_integer_exponents : rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedForm, rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate]) (by simp)
    rubi04_01_06Rule043LinearInCosOverSquareOfLinearInCosAndSinClosedFormNondegenerate_holds_real_integer_exponents
