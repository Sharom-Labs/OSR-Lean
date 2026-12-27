module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MiscellaneousAlgebraic
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate : CalculusRule := {rubi01_04_01Rule034TwoFunctionPowersRewriting with
  id := rubi01_04_01Rule034TwoFunctionPowersRewriting.id ++ "Nondegenerate", conditions := [.int (.var "m")] ++ [.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0))]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.conditions rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.body rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.integrals[0].2 _root_.OSR.Toolkit.reciprocalOfBPowerM := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have guard := gs rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate,rubi01_04_01Rule034TwoFunctionPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.reciprocalOfBPowerM,Condition.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate,rubi01_04_01Rule034TwoFunctionPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.reciprocalOfBPowerM,hm] at source
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate,rubi01_04_01Rule034TwoFunctionPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.reciprocalOfBPowerM,hm,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have summn : I.toInt? ((env "m")+(env "n"))=some (jm+jn) := (I.toInt?_eq _ _).2 (by rw [vm,vn];push_cast;ring)
  project [rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate,rubi01_04_01Rule034TwoFunctionPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.reciprocalOfBPowerM,hm,hn,summn] at source ⊢
  have branch : env "b"≠0 ∨ jm=0 := by
    rcases guard with h|h
    · exact Or.inl h
    · right
      exact_mod_cast (show (jm:K)=0 by rw [←vm,h])
  obtain ⟨neg,nz,shift,val⟩ := zpow_mul_zpow_mul_eq_combined_zpow (env "b") (env "v") jm jn branch (by grind) (by intro h; exact mul_ne_zero (by grind) (by grind))
  grind

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfBPowerM) (by decide) (rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfBPowerM) (by decide) (rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting _root_.OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting _root_.OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting
  _root_.OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting _root_.OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting _root_.OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #34: an integer power of `v` joins a power of `b v`. -/
theorem rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.conditions rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.body
      rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.result rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "m" = m, env "n" = n, env "v" = v, env "Fx" = Fx at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨-, hB⟩ := hF
  have hB0 := K.ne_zero _ _ hB
  have hb := left_ne_zero_of_mul hB0
  simp only [K.pow_int]
  refine ⟨K.defined_of_eq_add_int k hB (add_comm _ _), fun Φ h1 =>
    ⟨⟨K.int_defined b k hb, Or.inl (zpow_ne_zero k hb)⟩, ?_⟩⟩
  convert h1.const_mul (b ^ k)⁻¹ using 1
  rw [K.pow_eq_pow_mul_zpow k hB0 (add_comm _ _), mul_zpow]
  field_simp [zpow_ne_zero k hb]

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_real : rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_off_all_cuts : rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting_holds_complex_integer_exponents : rubi01_04_01Rule034TwoFunctionPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting, rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting_holds_off_all_cuts : rubi01_04_01Rule034TwoFunctionPowersRewriting.HoldsOffAllCuts .complex :=
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting, rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting_holds_real : rubi01_04_01Rule034TwoFunctionPowersRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting, rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting_holds_real_integer_exponents : rubi01_04_01Rule034TwoFunctionPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting, rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_04_01Rule034TwoFunctionPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_04_01Rule034TwoFunctionPowersRewritingNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting.conditions rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting.body rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting.result rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "v" = v, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨-, ⟨k1, hi1⟩, Hg1, ⟨k2, hi2⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = -(k1 : 𝕜) + (k2 : 𝕜) + 1 / 2 := by linear_combination hi2
  obtain ⟨H6, H7⟩ := hF
  have hr1 := L.root_of_half _ _ (-k1 + k2 + 1) H6 (by push_cast; ring)
  have hz1 : a ^ (-k1 + k2) = a ^ k2
      * (a ^ k1)⁻¹ := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) H2 1 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : v ^ (-k1 + k2) = v ^ k2
      * (v ^ k1)⁻¹ := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) H3 1 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (a * v) ^ (-k1 + k2) = a ^ k2 * (a ^ k1)⁻¹ * (v ^ k2 * (v ^ k1)⁻¹) := by
    rw [show a * v = a * v by ring, mul_zpow, hz1, hz2]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a * v) (e := -(k1 : 𝕜) + (k2 : 𝕜) + 1 / 2) (r := I.root (a * v) 2
      * (a ^ k2 * (a ^ k1)⁻¹ * (v ^ k2 * (v ^ k1)⁻¹))) (-k1 + k2) H6
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k1 H7 (by ring)
  have hz3 : b ^ (k1 - 1) = b ^ k1
      * b⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz4 : v ^ (k1 - 1) = v ^ k1
      * v⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb2 : (b * v) ^ (k1 - 1) = b ^ k1 * b⁻¹ * (v ^ k1 * v⁻¹) := by
    rw [show b * v = b * v by ring, mul_zpow, hz3, hz4]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := b * v) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (b * v) 2 * (b ^ k1
      * b⁻¹ * (v ^ k1 * v⁻¹))) (k1 - 1) H7
      (by push_cast; ring) (by rw [hb2])
  have hz5 : a ^ (-k1 + k2 + 1) = a ^ k2 * (a ^ k1)⁻¹
      * a := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) H2 1 (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := a) (e := -(k1 : 𝕜) + (k2 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := a ^ k2
      * (a ^ k1)⁻¹ * a) (-k1 + k2 + 1) (H2)
      (by push_cast; ring) (hz5)
  have hp4 := L.pow_eq_of_zpow_eq (v := b) (e := (k1 : 𝕜) - 1 / 2 + -1 * 1 * 2⁻¹) (r := b ^ k1
      * b⁻¹) (k1 - 1) (H4)
      (by push_cast; ring) (hz3)
  have hp5 := L.pow_eq_of_zpow_eq (v := v) (e := -(k1 : 𝕜) + (k2 : 𝕜) + 1 / 2 + ((k1 : 𝕜) - 1 / 2)) (r := v ^ k2) k2 (H3)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨hp5.1, ⟨⟨⟨hp3.1, hp4.1⟩, hr2⟩, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))⟩, ?_⟩
  have hx1 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : v ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx3 : I.root (a * v) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  have hs1 := L.root_sq _ hr1
  generalize I.root (a * v) 2 = X1 at *
  generalize a ^ k2 = X2 at *
  generalize a ^ k1 = X3 at *
  generalize v ^ k2 = X4 at *
  generalize v ^ k1 = X5 at *
  generalize I.root (b * v) 2 = X6 at *
  generalize b ^ k1 = X7 at *
  have hd_hs1 : v ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : a = X1 ^ 2 / v := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  field_simp

theorem rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting_holds_real : rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting.HoldsForAllExponents .real := rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting_holds_off_all_cuts : rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting.HoldsOffAllCuts .complex := rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting.conditions rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting.body rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting.result rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "v" = v, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨-, ⟨k1, hi1⟩, -, ⟨k2, hi2⟩, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : m = -(k1 : 𝕜) + (k2 : 𝕜) - 1 / 2 := by linear_combination hi2
  obtain ⟨H6, H7⟩ := hF
  have hr1 := L.root_of_half _ _ (-k1 + k2) H6 (by push_cast; ring)
  have hz1 : a ^ (-k1 + k2 - 1) = a ^ k2 * (a ^ k1)⁻¹
      * a⁻¹ := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) H2 1 (-1) (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz2 : v ^ (-k1 + k2 - 1) = v ^ k2 * (v ^ k1)⁻¹
      * v⁻¹ := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) H3 1 (-1) (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (a * v) ^ (-k1 + k2 - 1) = a ^ k2 * (a ^ k1)⁻¹ * a⁻¹ * (v ^ k2 * (v ^ k1)⁻¹
      * v⁻¹) := by
    rw [show a * v = a * v by ring, mul_zpow, hz1, hz2]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a * v) (e := -(k1 : 𝕜) + (k2 : 𝕜) - 1 / 2) (r := I.root (a * v) 2
      * (a ^ k2 * (a ^ k1)⁻¹ * a⁻¹ * (v ^ k2 * (v ^ k1)⁻¹ * v⁻¹))) (-k1 + k2 - 1) H6
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ (k1 + 1) H7 (by push_cast; ring)
  have hb2 : (b * v) ^ k1 = b ^ k1 * v ^ k1 := by
    rw [show b * v = b * v by ring, mul_zpow]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := b * v) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (b * v) 2 * (b ^ k1
      * v ^ k1)) k1 H7
      (by ring) (by rw [hb2])
  have hp3 := L.pow_eq_of_zpow_eq (v := a) (e := -(k1 : 𝕜) + (k2 : 𝕜) - 1 / 2 + -1 * 1 * 2⁻¹) (r := a ^ k2
      * (a ^ k1)⁻¹ * a⁻¹) (-k1 + k2 - 1) (H2)
      (by push_cast; ring) (hz1)
  have hz3 : b ^ (k1 + 1) = b ^ k1
      * b := zpow_eq_of_exponent_shift (n := k1) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := b) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := b ^ k1 * b) (k1 + 1) (H4)
      (by push_cast; ring) (hz3)
  have hp5 := L.pow_eq_of_zpow_eq (v := v) (e := -(k1 : 𝕜) + (k2 : 𝕜) - 1 / 2 + ((k1 : 𝕜) + 1 / 2)) (r := v ^ k2) k2 (H3)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨hp5.1, ⟨⟨⟨hp3.1, hp4.1⟩, hr1⟩, hr2, (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H7))⟩, ?_⟩
  have hx1 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : v ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx3 : I.root (b * v) 2 ≠ 0 := (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H7))
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ hr2
  generalize I.root (a * v) 2 = X1 at *
  generalize a ^ k2 = X2 at *
  generalize a ^ k1 = X3 at *
  generalize v ^ k2 = X4 at *
  generalize v ^ k1 = X5 at *
  generalize I.root (b * v) 2 = X6 at *
  generalize b ^ k1 = X7 at *
  have hd_hs1 : v ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : a = X1 ^ 2 / v := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  have hd_hs2 : v ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : b = X6 ^ 2 / v := (eq_div_iff hd_hs2).2 (by linear_combination -hs2)
  field_simp

theorem rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting_holds_real : rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting.HoldsForAllExponents .real := rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting_holds_off_all_cuts : rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting.HoldsOffAllCuts .complex := rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting.conditions rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting.body rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting.result rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "v" = v, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨-, -, ⟨k1, hi1⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a) (e := -n + (k1 : 𝕜) + n) (r := a ^ k1) k1 (H2)
      (by ring) (rfl)
  have hb1 : (a * v) ^ k1 = a ^ k1 * v ^ k1 := by
    rw [show a * v = a * v by ring, mul_zpow]
  have hp2 := L.shift (v := a * v) (e := n) (r := (P.pow (a * v) (-n + (k1 : 𝕜)))⁻¹ * (a ^ k1
      * v ^ k1)) (-1) k1 H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := v) (e := -n + (k1 : 𝕜) + n) (r := v ^ k1) k1 (H3)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨hp3.1, ⟨⟨hp1.1, H6⟩, hp2.1,
      mul_ne_zero (inv_ne_zero ((L.pow_ne H5))) (mul_ne_zero ((zpow_ne_zero k1 H2)) ((zpow_ne_zero k1 H3)))⟩, ?_⟩
  have hx1 : P.pow (a * v) (-n + (k1 : 𝕜)) ≠ 0 := (L.pow_ne H5)
  have hx2 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx3 : v ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  generalize P.pow (b * v) n = X1 at *
  generalize P.pow (a * v) (-n + (k1 : 𝕜)) = X2 at *
  generalize a ^ k1 = X3 at *
  generalize v ^ k1 = X4 at *
  field_simp

theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_holds_real : rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting.HoldsForAllExponents .real := rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_holds_off_all_cuts : rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting.HoldsOffAllCuts .complex := rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
