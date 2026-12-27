module

public import OSR.SymbolicDerivative.ComplexLaws
public import OSR.Toolkit.HalfPowerLaws
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsSqrtQuarticSubstitutionComplex -- shake: keep (export reads the proof through this layout module)
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.Toolkit.Algebraic
import OSR.Toolkit.QuadraticPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate : CalculusRule := {rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting with
  id := rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting.id ++ "Nondegenerate", conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "p")] ++ [.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0))]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.conditions rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.body rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.integrals[0].2 _root_.OSR.Toolkit.reciprocalOfCPowerP := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have doubled := gs rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at doubled
  have rel := gs rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at rel
  have guard := gs rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.conditions[3] (by exact List.getElem_mem ..)
  project [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  have dn2 : I.toInt? (env "n2")=some (2*jn) := by rwa [doubled]
  project [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hn,dbln,dblp,dn2] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  rw [zpow_two_mul_eq_sq z jn] at source ⊢
  obtain ⟨neg,nz,shift,val⟩ := quadratic_zpow_eq_square_of_discriminant_zero (env "a") (env "b") (env "c") (z^jn) jp (by linear_combination rel) branch (by grind)
  grind

theorem rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_02_02_01Rule030QuarticTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #3 with its nondegeneracy condition: at `a = n = u = 1`, `b = c = p = 0`, the integrand is `1`,
but the integral contains a power of `0`. -/
theorem rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_not_holds_real :
    ¬rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s =>
    if s = "a" ∨ s = "n" ∨ s = "u" then 1 else if s = "n2" then 2 else 0
  have hcs : ∀ c ∈ rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.real, FieldInterpretation.real, env]
    exact ⟨⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩, 0, (intValue?_eq_some_iff _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.body := by
    have hn : ∀ᶠ x in 𝓝 (1 : ℝ), x ≠ 0 := eventually_ne_nhds one_ne_zero
    simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers,
      PowerExtension.real, FieldInterpretation.real, env,
      Function.update]
    exact ⟨hn.mono fun x h => Or.inr ⟨h, 1, by simp⟩, hn.mono fun x h => Or.inr ⟨h, 2, by simp⟩⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers,
      PowerExtension.real, FieldInterpretation.real, env,
      Function.update] at hI

/-- The same constants over `ℂ`. -/
theorem rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_not_holds_complex :
    ¬rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s =>
    if s = "a" ∨ s = "n" ∨ s = "u" then 1 else if s = "n2" then 2 else 0
  have hcs : ∀ c ∈ rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env
    c := by
    simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, FieldInterpretation.complex, env]
    exact ⟨⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩, 0, (intValue?_eq_some_iff _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.body := by
    have hn : ∀ᶠ x in 𝓝 (1 : ℂ), x ≠ 0 := eventually_ne_nhds one_ne_zero
    simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update]
    exact ⟨hn.mono fun x h => Or.inr ⟨h, 1, by simp⟩, hn.mono fun x h => Or.inr ⟨h, 2, by simp⟩⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update] at hI

theorem rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_not_holds_with_principal_values :
    ¬rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.HoldsWithPrincipalValues .complex := by
  intro h
  let env : String → ℂ := fun s =>
    if s = "a" ∨ s = "n" ∨ s = "u" then 1 else if s = "n2" then 2 else 0
  have hcs : ∀ c ∈ rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env
    c := by
    simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, FieldInterpretation.complex, env]
    exact ⟨⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩, 0, (intValue?_eq_some_iff _ _).2 (by simp)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate.body := by
    have hn : ∀ᶠ x in 𝓝 (1 : ℂ), x ≠ 0 := eventually_ne_nhds one_ne_zero
    simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update]
    exact ⟨hn.mono fun x h => Or.inr ⟨h, 1, by simp⟩, hn.mono fun x h => Or.inr ⟨h, 2, by simp⟩⟩
  have hI := ((h.reduction_at rfl env (by constants_off_cuts [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, env]) hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update] at hI

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting, rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting, rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_01Rule002TrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule002TrinomialPowerRewriting.conditions rubi01_02_02_01Rule002TrinomialPowerRewriting.body rubi01_02_02_01Rule002TrinomialPowerRewriting.result rubi01_02_02_01Rule002TrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule002TrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H5)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H5)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2] at H9 ⊢
  have hn2 : 2 * P.pow x n * c + b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow x n + c * P.pow x n ^ 2 = (2 * P.pow x n
        * c + b) * ((2 * P.pow x n * c + b) / (4
        * c)) by (generalize P.pow x n = X1 at *; field_simp; ring), h, zero_mul])
  have hz1 : (2 * P.pow x n * c + b) ^ (2 * k1) = ((2 * P.pow x n
      * c + b) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn2 2 0 (by ring) (by simp only [zpow_ofNat,
      pow_zero, mul_one])
  have hz2 : (2 : 𝕜) ^ (-(2
      * k1)) = (((2 : 𝕜) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -b ^ 2 / ((-1) * 4 * c) + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := ((2 * P.pow x n * c + b) ^ k1) ^ 2
      * (((2 : 𝕜) ^ k1) ^ 2)⁻¹ * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow x n + c * P.pow x n ^ 2 = (2 * P.pow x n
          * c + b) ^ (2 : ℤ) * (2 : 𝕜) ^ (-2 : ℤ)
          * c ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul (2 * P.pow x n * c + b), ← zpow_mul (2 : 𝕜), ← zpow_mul c,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b * 2⁻¹ + c * P.pow x n ≠ 0 := by
    rw [show b * 2⁻¹ + c * P.pow x n = (1 / 2) * (2 * P.pow x n * c + b) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hp4 := L.pow_eq_of_zpow_eq (v := b * 2⁻¹ + c * P.pow x n) (e := 2 * (k1 : 𝕜)) (r := ((2 * P.pow x n
      * c + b) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b * 2⁻¹ + c * P.pow x n = (2 * P.pow x n * c + b)
          * (2 : 𝕜) ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp; ring), mul_zpow,
          ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨H7, hp4.1⟩, ⟨hp2.1, (zpow_ne_zero k1 H5)⟩, ?_⟩
  ring

theorem rubi01_02_02_01Rule002TrinomialPowerRewriting_holds_real : rubi01_02_02_01Rule002TrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_02_01Rule002TrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_01Rule002TrinomialPowerRewriting_holds_complex : rubi01_02_02_01Rule002TrinomialPowerRewriting.HoldsForAllExponents .complex := rubi01_02_02_01Rule002TrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
