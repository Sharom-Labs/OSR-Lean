module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04.StatedRules001To041
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.QuadraticPowers
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate : CalculusRule := {rubi01_02_01_04Rule001TwoQuadraticPowersRewriting with
  id := rubi01_02_01_04Rule001TwoQuadraticPowersRewriting.id ++ "Nondegenerate", conditions := [.eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "p")] ++ [.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0))]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_weightedRecurrenceStep [CharZero K] (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate.conditions rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate.body rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate.integrals[0].2 _root_.OSR.Toolkit.reciprocalOfCPowerP := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate,rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,Condition.Holds] at rel
  have guard := gs rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate,rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,Condition.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate,rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate,rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hp,hq] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate,rubi01_02_01_04Rule001TwoQuadraticPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,_root_.OSR.Toolkit.reciprocalOfCPowerP,hp,hq,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := quadratic_zpow_eq_square_of_discriminant_zero (env "a") (env "b") (env "c") z jp (by linear_combination rel) branch (by grind)
  grind

theorem rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.5 #5: raising `p` by 1 and lowering `q` by 1. -/
theorem rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule012TwoQuadraticPowersReduction.conditions
      rubi01_02_01_04Rule012TwoQuadraticPowersReduction.body rubi01_02_01_04Rule012TwoQuadraticPowersReduction.result
      rubi01_02_01_04Rule012TwoQuadraticPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_04Rule012TwoQuadraticPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + e * v + f * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t + f * t ^ 2) (q + (-1)) = P.pow (d + e * t + f * t ^ 2) q /
    (d + e * t + f * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t + f * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W3 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_real : rubi01_02_01_04Rule012TwoQuadraticPowersReduction.HoldsForAllExponents .real :=
  rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_complex : rubi01_02_01_04Rule012TwoQuadraticPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Rule012TwoQuadraticPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.1.5 #6: raising `p` by 1 and lowering `q` by 1. -/
theorem rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction.conditions
      rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction.body rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction.result
      rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + f * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + f * t ^ 2) (q + (-1)) = P.pow (d + f * t ^ 2) q / (d + f * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + f * t ^ 2) (q + (-1)) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Rule013QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.1.5 #8: raising `p` by 1. -/
theorem rubi01_02_01_04Rule015TwoQuadraticPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule015TwoQuadraticPowersReduction.conditions
      rubi01_02_01_04Rule015TwoQuadraticPowersReduction.body rubi01_02_01_04Rule015TwoQuadraticPowersReduction.result
      rubi01_02_01_04Rule015TwoQuadraticPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_04Rule015TwoQuadraticPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn3, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + e * v + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t + f * t ^ 2) (q + 1) = P.pow (d + e * t + f * t ^ 2) q *
    (d + e * t + f * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t + f * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : (c * d + -(a * f)) ^ 2 + (a * e + -(b * d)) * (c * e + -(b * f)) = w3 at *
  generalize hw4 : p + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  grind

theorem rubi01_02_01_04Rule015TwoQuadraticPowersReduction_holds_real : rubi01_02_01_04Rule015TwoQuadraticPowersReduction.HoldsForAllExponents .real :=
  rubi01_02_01_04Rule015TwoQuadraticPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Rule015TwoQuadraticPowersReduction_holds_complex : rubi01_02_01_04Rule015TwoQuadraticPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Rule015TwoQuadraticPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.1.5 #9: raising `p` by 1. -/
theorem rubi01_02_01_04Rule016QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule016QuadraticPowerTimesQuadraticBinomialPowerReduction.conditions
      rubi01_02_01_04Rule016QuadraticPowerTimesQuadraticBinomialPowerReduction.body rubi01_02_01_04Rule016QuadraticPowerTimesQuadraticBinomialPowerReduction.result
      rubi01_02_01_04Rule016QuadraticPowerTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_04Rule016QuadraticPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + f * t ^ 2) (q + 1) = P.pow (d + f * t ^ 2) q * (d + f * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + f * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + f * t ^ 2) q = W4 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : b ^ 2 * d * f + (c * d + -(a * f)) ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_04Rule016QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_04Rule016QuadraticPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_04Rule016QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Rule016QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_04Rule016QuadraticPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Rule016QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #18: splitting into two integrals. -/
theorem rubi01_02_01_04Rule021OneOverTwoQuadraticsExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule021OneOverTwoQuadraticsExpansion.conditions
      rubi01_02_01_04Rule021OneOverTwoQuadraticsExpansion.body rubi01_02_01_04Rule021OneOverTwoQuadraticsExpansion.result
      rubi01_02_01_04Rule021OneOverTwoQuadraticsExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_04Rule021OneOverTwoQuadraticsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x + c * x ^ 2 = 0 ∨ P.powDefined (a + b * x + c * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d + e * x + f * x ^ 2 = 0 ∨ P.powDefined (d + e * x + f * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba h1 h2
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hz3 : d + e * t + f * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : c ^ 2 * d ^ 2 + -(b * c * d * e) + a * c * e ^ 2 + b ^ 2 * d * f +
    -(2 * a * c * d * f) + -(a * b * e * f) + a ^ 2 * f ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz3
  grind

theorem rubi01_02_01_04Rule021OneOverTwoQuadraticsExpansion_holds_real : rubi01_02_01_04Rule021OneOverTwoQuadraticsExpansion.HoldsForAllExponents .real :=
  rubi01_02_01_04Rule021OneOverTwoQuadraticsExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Rule021OneOverTwoQuadraticsExpansion_holds_complex : rubi01_02_01_04Rule021OneOverTwoQuadraticsExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Rule021OneOverTwoQuadraticsExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.4 #19: splitting into two integrals. -/
theorem rubi01_02_01_04Rule022OneOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule022OneOverProductOfQuadraticAndQuadraticBinomialExpansion.conditions
      rubi01_02_01_04Rule022OneOverProductOfQuadraticAndQuadraticBinomialExpansion.body rubi01_02_01_04Rule022OneOverProductOfQuadraticAndQuadraticBinomialExpansion.result
      rubi01_02_01_04Rule022OneOverProductOfQuadraticAndQuadraticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_04Rule022OneOverProductOfQuadraticAndQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn1, hn2⟩ := hcs
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x + c * x ^ 2 = 0 ∨ P.powDefined (a + b * x + c * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d + f * x ^ 2 = 0 ∨ P.powDefined (d + f * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba h1 h2
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hz3 : d + f * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c ^ 2 * d ^ 2 + b ^ 2 * d * f + -(2 * a * c * d * f) + a ^ 2 * f ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz3
  grind

theorem rubi01_02_01_04Rule022OneOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_real : rubi01_02_01_04Rule022OneOverProductOfQuadraticAndQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_01_04Rule022OneOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Rule022OneOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_complex : rubi01_02_01_04Rule022OneOverProductOfQuadraticAndQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Rule022OneOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.5 #10: raising `p` by 1. -/
theorem rubi01_02_01_04Rule017QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule017QuadraticBinomialPowerTimesQuadraticPowerReduction.conditions
      rubi01_02_01_04Rule017QuadraticBinomialPowerTimesQuadraticPowerReduction.body
        rubi01_02_01_04Rule017QuadraticBinomialPowerTimesQuadraticPowerReduction.result
      rubi01_02_01_04Rule017QuadraticBinomialPowerTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_04Rule017QuadraticBinomialPowerTimesQuadraticPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn3, hn4, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + e * v + f * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t + f * t ^ 2) (q + 1) = P.pow (d + e * t + f * t ^ 2) q *
    (d + e * t + f * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t + f * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t + f * t ^ 2) q = W2 at *
  generalize P.pow (a + c * t ^ 2) (p + 1) = W3 at *
  generalize P.pow (a + c * t ^ 2) p = W4 at *
  generalize hz1 : a + c * t ^ 2 = z1 at *
  generalize hz2 : d + e * t + f * t ^ 2 = z2 at *
  generalize hw1 : e ^ 2 + -(4 * d * f) = w1 at *
  generalize hw2 : a * c * e ^ 2 + (c * d + -(a * f)) ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_04Rule017QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_04Rule017QuadraticBinomialPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real
  :=
  rubi01_02_01_04Rule017QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Rule017QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_04Rule017QuadraticBinomialPowerTimesQuadraticPowerReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Rule017QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.5 #12: lowering `p` by 2. -/
theorem rubi01_02_01_04Rule019QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule019QuadraticPowerTimesQuadraticBinomialPowerReduction.conditions
      rubi01_02_01_04Rule019QuadraticPowerTimesQuadraticBinomialPowerReduction.body
        rubi01_02_01_04Rule019QuadraticPowerTimesQuadraticBinomialPowerReduction.result
      rubi01_02_01_04Rule019QuadraticPowerTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_04Rule019QuadraticPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn4, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + f * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + f * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + (-1)) = P.pow (a + b * t + c * t ^ 2) p /
    (a + b * t + c * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a + b * t + c * t ^ 2) (p + (-2)) = P.pow (a + b * t + c * t ^ 2) p /
    (a + b * t + c * t ^ 2) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d + f * t ^ 2) (q + 1) = P.pow (d + f * t ^ 2) q * (d + f * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t + c * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) (p + (-2)) = W2 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W3 at *
  generalize P.pow (d + f * t ^ 2) (q + 1) = W4 at *
  generalize P.pow (d + f * t ^ 2) q = W5 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hz2 : d + f * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + q = w2 at *
  generalize hw3 : 2 * p + 2 * q + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_04Rule019QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_04Rule019QuadraticPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real
  :=
  rubi01_02_01_04Rule019QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Rule019QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_04Rule019QuadraticPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Rule019QuadraticPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Rule018TwoQuadraticPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule018TwoQuadraticPowersReduction.conditions rubi01_02_01_04Rule018TwoQuadraticPowersReduction.body rubi01_02_01_04Rule018TwoQuadraticPowersReduction.result rubi01_02_01_04Rule018TwoQuadraticPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Rule018TwoQuadraticPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Rule018TwoQuadraticPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e,
      env "f" = f, env "q" = q at *
  obtain ⟨H1, H2, Ho1, H3, H4, -, -, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1) (r := P.pow (d + e * x + f
      * x ^ 2) q * (d + e * x + f * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1 + -1) (r := P.pow (a + b
      * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x + f
      * x ^ 2) q) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 2) (r := P.pow (a + b * x + c
      * x ^ 2) p * ((a + b * x + c * x ^ 2) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H8))) (H3)) (H4)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H8))) (H3)) (H4)⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x + f * x ^ 2) q = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : p + q = D2 at *
  generalize eD3 : 2 * p + 2 * q + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Rule018TwoQuadraticPowersReduction_holds_real : rubi01_02_01_04Rule018TwoQuadraticPowersReduction.HoldsForAllExponents .real := rubi01_02_01_04Rule018TwoQuadraticPowersReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Rule018TwoQuadraticPowersReduction_holds_complex : rubi01_02_01_04Rule018TwoQuadraticPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Rule018TwoQuadraticPowersReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction.body rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction.result rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f,
      env "q" = q at *
  obtain ⟨H1, Ho1, H2, H3, -, -, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + c * x ^ 2) p
      * (a + c * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1) (r := P.pow (d + e * x + f
      * x ^ 2) q * (d + e * x + f * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 1 + -1) (r := P.pow (a + c * x ^ 2) p
      * ((a + c * x ^ 2) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x + f * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + e * x + f
      * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + c * x ^ 2) (e := p + -1 * 2) (r := P.pow (a + c * x ^ 2) p
      * ((a + c * x ^ 2) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H9⟩, ⟨⟨⟨hp1.1, hp2.1⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H6))) (H2)) (H3)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H6))) (H2)) (H3)⟩, ?_⟩
  have hx1 : a + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (a + c * x ^ 2) p = X1 at *
  generalize P.pow (d + e * x + f * x ^ 2) q = X2 at *
  generalize eD1 : a + c * x ^ 2 = D1 at *
  generalize eD2 : p + q = D2 at *
  generalize eD3 : 2 * p + 2 * q + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Rule020QuadraticBinomialPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting_holds_complex_integer_exponents : rubi01_02_01_04Rule001TwoQuadraticPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_01_04Rule001TwoQuadraticPowersRewriting, rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_04Rule001TwoQuadraticPowersRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_01_04Rule001TwoQuadraticPowersRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_04Rule001TwoQuadraticPowersRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_04Rule001TwoQuadraticPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_04Rule001TwoQuadraticPowersRewriting_holds_real_integer_exponents : rubi01_02_01_04Rule001TwoQuadraticPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_01_04Rule001TwoQuadraticPowersRewriting, rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_04Rule001TwoQuadraticPowersRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_01_04Rule001TwoQuadraticPowersRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_04Rule001TwoQuadraticPowersRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_04Rule001TwoQuadraticPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_04Rule001TwoQuadraticPowersRewritingNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Rule002TwoQuadraticPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule002TwoQuadraticPowersRewriting.conditions rubi01_02_01_04Rule002TwoQuadraticPowersRewriting.body rubi01_02_01_04Rule002TwoQuadraticPowersRewriting.result rubi01_02_01_04Rule002TwoQuadraticPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Rule002TwoQuadraticPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e,
      env "f" = f, env "q" = q at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : c = a * f / d := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain rfl : b = a * e / d := (eq_div_iff (H5)).2 (by linear_combination hq2)
  obtain ⟨H9, H10⟩ := hF
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (a * f / d * f⁻¹)) := by
    rcases Ho1 with h | ⟨-, hHo1⟩
    · exact Or.inl h
    refine Or.inr ?_
    · rw [show a * f / d * f⁻¹ = (a * f / d * f⁻¹) by (field_simp)]
      exact hHo1
  have hs_1 : a + a * e / d * x + a * f / d * x ^ 2 = (a * f / d * f⁻¹) * ((d + e * x + f
      * x ^ 2)) := by field_simp
  have hk1 := L.scale (a * f / d * f⁻¹) ((d + e * x + f * x ^ 2)) p hc_1 (by rw [← hs_1]; exact H9)
  have hp1 : P.powDefined (a + a * e / d * x + a * f / d * x ^ 2) p ∧ P.pow (a + a * e / d
      * x + a * f / d * x ^ 2) p = P.pow (a * f / d * f⁻¹) p * P.pow (d + e * x + f * x ^ 2) p :=
      ⟨H9, by rw [hs_1, hk1.2.2]⟩
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := d + e * x + f * x ^ 2) (e := p + q) (r := P.pow (d + e * x + f
      * x ^ 2) p * P.pow (d + e * x + f * x ^ 2) q) 1 1 0 hk1.2.1 H10
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨hp2.1, ⟨H7, hk1.1⟩, ?_⟩
  ring

theorem rubi01_02_01_04Rule002TwoQuadraticPowersRewriting_holds_real : rubi01_02_01_04Rule002TwoQuadraticPowersRewriting.HoldsForAllExponents .real := rubi01_02_01_04Rule002TwoQuadraticPowersRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_01_04Rule002TwoQuadraticPowersRewriting_holds_complex : rubi01_02_01_04Rule002TwoQuadraticPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Rule002TwoQuadraticPowersRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion.conditions rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion.body rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion.result rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hc0, hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  have hs1 := L.root_sq _ hr
  have hf : (b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * x) *
      (b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * x) = 4 * c * (a + b * x + c * x ^ 2) := by
    linear_combination -hs1
  have hf0 := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero (mul_ne_zero (by norm_num : (4 : 𝕜) ≠ 0) hc0) hp)
  refine ⟨⟨⟨⟨hr, h1⟩, mul_ne_zero hf0.1 hs⟩, ⟨hr, h1⟩, mul_ne_zero hf0.2 hs⟩, ⟨⟨hr, hq⟩, hr, hq⟩, ?_⟩
  have hv : a + b * x + c * x ^ 2 = (4 * c)⁻¹ * ((b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 +
      2 * c * x) * (b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * x)) := by
    rw [hf]; field_simp
  rw [hv]
  generalize I.root (d + e * x + f * x ^ 2) 2 = s at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  obtain ⟨hf1, hf2⟩ := hf0
  clear hf hv hs1 h1 h2 hp
  generalize e1 : b + -1 * q + 2 * c * x = D1 at *
  generalize e2 : b + q + 2 * c * x = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_off_all_cuts : rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsOffAllCuts .complex := rubi01_02_01_04Rule027OneOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion.conditions rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion.body rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion.result rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  have h2q := mul_ne_zero two_ne_zero hq
  refine ⟨⟨⟨hr, h1, h2⟩, hr, h1, h2⟩, ⟨⟨hr, h2q⟩, hr, h2q⟩, ?_⟩
  generalize I.root (d + e * x + f * x ^ 2) 2 = s at *
  generalize I.root ((c * d + -1 * a * f) ^ 2 + -1 * (b * d + -1 * a * e) * (c * e + -1 * b * f)) 2 = q at *
  clear h2q
  field_simp
  ring

theorem rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_off_all_cuts : rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsOffAllCuts .complex := rubi01_02_01_04Rule030OneOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.conditions rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.body rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.result rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at *
  obtain ⟨hc0, hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  have hs1 := L.root_sq _ hr
  generalize I.root (d + f * x ^ 2) 2 = s at *
  generalize hqv : I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have hf : (b + -1 * q + 2 * c * x) * (b + q + 2 * c * x) = 4 * c * (a + b * x + c * x ^ 2) := by
    linear_combination -hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero (mul_ne_zero (by norm_num) hc0) hp)
  have hd1 := mul_ne_zero hf1 hs
  have hd2 := mul_ne_zero hf2 hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hv : a + b * x + c * x ^ 2 = (4 * c)⁻¹ * ((b + -1 * q + 2 * c * x) *
      (b + q + 2 * c * x)) := by
    rw [hf]; field_simp
  rw [hv]
  clear hf hv hs1 h1 h2 hp hd1 hd2 hqv hr
  generalize e1 : b + -1 * q + 2 * c * x = D1 at *
  generalize e2 : b + q + 2 * c * x = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_off_all_cuts : rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_01_04Rule028OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.conditions rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.body rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.result rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h2q := mul_ne_zero two_ne_zero hq
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.root (d + e * x + f * x ^ 2) 2 = s at *
  generalize I.root ((c * d + -1 * a * f) ^ 2 + a * c * e ^ 2) 2 = q at *
  clear h2q
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  field_simp
  ring

theorem rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_off_all_cuts : rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.HoldsOffAllCuts .complex := rubi01_02_01_04Rule031OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.conditions rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.body rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.result rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  have ha : a ≠ 0 := by tauto
  have h1 : I.rootDefined (-1 * a * c) 2 := by tauto
  obtain ⟨hT, hs⟩ : a + c * x ^ 2 ≠ 0 ∧ I.root (d + e * x + f * x ^ 2) 2 ≠ 0 := by
    rw [← mul_ne_zero_iff]; tauto
  have hs1 := L.root_sq _ h1
  generalize I.root (d + e * x + f * x ^ 2) 2 = s at *
  generalize I.root (-1 * a * c) 2 = q at *
  have hf : (a + -1 * q * x) * (a + q * x) = a * (a + c * x ^ 2) := by
    linear_combination -x ^ 2 * hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero ha hT)
  have hd1 := mul_ne_zero hf1 hs
  have hd2 := mul_ne_zero hf2 hs
  refine ⟨by tauto, ?_⟩
  have hv' : a + c * x ^ 2 = a⁻¹ * ((a + -1 * q * x) * (a + q * x)) := by rw [hf]; field_simp
  rw [hv']
  clear hc hv hF hf hv' hs1 h1 hT hd1 hd2
  generalize e1 : a + -1 * q * x = D1 at *
  generalize e2 : a + q * x = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads], fun E _ =>
    rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.heads], fun E _ =>
    rubi01_02_01_04Rule029OneOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
