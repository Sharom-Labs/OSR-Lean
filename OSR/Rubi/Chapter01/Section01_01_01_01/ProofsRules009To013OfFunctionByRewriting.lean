module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
public import OSR.Toolkit.RealLinePowerLaws
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_01.Lemmas.PowerLaws
import OSR.Toolkit.Algebraic
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate : CalculusRule := {rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting with
  id := rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting.id ++ "Nondegenerate", conditions := [.int (.var "m")] ++ [.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0))]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate.conditions rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate.body rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate.integrals[0].2 _root_.OSR.Toolkit.oneOverAToThePowerM := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have guard := gs rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate,rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.oneOverAToThePowerM,Condition.Holds] at guard
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate,rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.oneOverAToThePowerM,hm] at source
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate,rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.oneOverAToThePowerM,hm,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have summp : I.toInt? ((env "m")+(env "p"))=some (jm+jp) := (I.toInt?_eq _ _).2 (by rw [vm,vp];push_cast;ring)
  project [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate,rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,_root_.OSR.Toolkit.oneOverAToThePowerM,hm,hp,summp] at source ⊢
  have branch : env "a"≠0 ∨ jm=0 := by
    rcases guard with h|h
    · exact Or.inl h
    · right
      exact_mod_cast (show (jm:K)=0 by rw [←vm,h])
  obtain ⟨neg,nz,shift,val⟩ := zpow_mul_zpow_mul_eq_combined_zpow (env "a") z jm jp branch (by grind) (by intro h; exact mul_ne_zero (by grind) (by grind))
  grind

theorem rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate.Holds .real := _root_.OSR.Toolkit.scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.oneOverAToThePowerM) (by decide) (rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate.Holds .complex := _root_.OSR.Toolkit.scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.oneOverAToThePowerM) (by decide) (rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- An integer power of `x` is absorbed by the power of `a x`, for every exponent `p`. -/
theorem rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate.conditions rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate.body rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate.result
      rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  have hm := hcs (.int (.var "m")) (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate, rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting])
  obtain ⟨-, k, hk⟩ := hm
  replace hk : env "m" = k := (I.toInt?_eq _ _).1 hk
  simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate, rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "m" = m, env "p" = p, env "u" = u at *
  subst hk
  obtain ⟨hX, hA⟩ := hF
  have hat := K.ne_zero _ _ hA.self_of_nhds
  have ha : a ≠ 0 := left_ne_zero_of_mul hat
  have ht : t ≠ 0 := right_ne_zero_of_mul hat
  refine ⟨hA.mono fun v hv => K.defined_of_eq_add_int k hv (add_comm _ _), fun Φ hΦ =>
    ⟨⟨K.int_defined a k ha, Or.inl ?_⟩, ?_⟩⟩
  · rw [K.pow_int]; exact zpow_ne_zero k ha
  convert hΦ.const_mul (P.pow (P.pow a k) (-1)) using 1
  rw [K.pow_neg_one, K.pow_int, K.pow_int, K.pow_eq_pow_mul_zpow k hat (add_comm (k : 𝕜) p), mul_zpow]
  have hak := zpow_ne_zero k ha
  field_simp

theorem rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_real : rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_off_all_cuts : rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_complex : rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_off_all_cuts

/-- The common power of `x` in 2 terms moves into the power of `e x`. -/
theorem rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (L : Toolkit.PowerLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.body rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.result
      rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.integrals := by
  intro env hcs t hF
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "p")) (by simp [rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting])
  have hc := hcs (.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)))
    (by simp [rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting])
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc hk
  simp [rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "u" = u, env "e" = e, env "m" = m, env "a" = a, env "r" = r, env "p" = p, env "b" = b, env "s" = s at *
  subst hk
  replace hc : (∃ j : ℤ, (k : 𝕜) * r = j) ∨ I.lt 0 e :=
    hc.imp (fun ⟨j, hj⟩ => ⟨j, (I.toInt?_eq _ _).1 hj⟩) id
  obtain ⟨hX, ⟨hR, hS0⟩, hB⟩ := hF
  obtain ⟨hD0, hE0⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (s + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v s = P.pow v r * P.pow v (s + -r) :=
    ⟨(hR.and hS0).mono fun v h => (K.pow_eq_pow_mul_pow_sub L h.1 h.2).1,
      (hR.and hS0).mono fun v h => (K.pow_eq_pow_mul_pow_sub L h.1 h.2).2⟩
  have hfac : ∀ᶠ v in 𝓝 t, a * P.pow v r + b * P.pow v s =
      P.pow v r * (a + b * P.pow v (s + -r)) := by
    filter_upwards [hE0] with v h0
    rw [h0]; ring
  have hI : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * P.pow v (s + -r)) (k : 𝕜) := by
    filter_upwards [hB, hfac] with v hv h
    exact K.int_defined _ k (right_ne_zero_of_mul (h ▸ K.ne_zero _ _ hv))
  obtain ⟨he, hne, -, hval⟩ := K.scaled L hX.self_of_nhds hR.self_of_nhds hc
  refine ⟨⟨(hX.and hR).mono fun v h => (K.scaled L h.1 h.2 hc).2.2.1, hD0, hI⟩,
    fun Φ hΦ => ⟨⟨he, Or.inl hne⟩, ?_⟩⟩
  simp only [K.pow_neg_one]
  convert hΦ.const_mul ((P.pow e (k * r))⁻¹) using 1
  rw [hval, hfac.self_of_nhds, K.pow_int, K.pow_int, mul_zpow]
  generalize P.pow e (k * r) = E at hne ⊢
  field_simp

theorem rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_real : rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_01_01.PowerLaws.real

theorem rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts : rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsOffAllCuts .complex :=
  rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_01_01.PowerLaws.complex

theorem rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts

/-- The common power of `x` in 3 terms moves into the power of `e x`. -/
theorem rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (L : Toolkit.PowerLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.body rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.result
      rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.integrals := by
  intro env hcs t hF
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "p")) (by simp [rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting])
  have hc := hcs (.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)))
    (by simp [rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting])
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc hk
  simp [rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "u" = u, env "e" = e, env "m" = m, env "a" = a, env "r" = r, env "p" = p, env "b" = b, env "s" = s, env "c" = c, env "t" = t' at *
  subst hk
  replace hc : (∃ j : ℤ, (k : 𝕜) * r = j) ∨ I.lt 0 e :=
    hc.imp (fun ⟨j, hj⟩ => ⟨j, (I.toInt?_eq _ _).1 hj⟩) id
  obtain ⟨hX, ⟨⟨hR, hS0⟩, hS1⟩, hB⟩ := hF
  obtain ⟨hD0, hE0⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (s + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v s = P.pow v r * P.pow v (s + -r) :=
    ⟨(hR.and hS0).mono fun v h => (K.pow_eq_pow_mul_pow_sub L h.1 h.2).1,
      (hR.and hS0).mono fun v h => (K.pow_eq_pow_mul_pow_sub L h.1 h.2).2⟩
  obtain ⟨hD1, hE1⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (t' + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v t' = P.pow v r * P.pow v (t' + -r) :=
    ⟨(hR.and hS1).mono fun v h => (K.pow_eq_pow_mul_pow_sub L h.1 h.2).1,
      (hR.and hS1).mono fun v h => (K.pow_eq_pow_mul_pow_sub L h.1 h.2).2⟩
  have hfac : ∀ᶠ v in 𝓝 t, a * P.pow v r + b * P.pow v s + c * P.pow v t' =
      P.pow v r * (a + b * P.pow v (s + -r) + c * P.pow v (t' + -r)) := by
    filter_upwards [hE0, hE1] with v h0 h1
    rw [h0, h1]; ring
  have hI : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * P.pow v (s + -r) + c * P.pow v (t' + -r)) (k : 𝕜) := by
    filter_upwards [hB, hfac] with v hv h
    exact K.int_defined _ k (right_ne_zero_of_mul (h ▸ K.ne_zero _ _ hv))
  obtain ⟨he, hne, -, hval⟩ := K.scaled L hX.self_of_nhds hR.self_of_nhds hc
  refine ⟨⟨(hX.and hR).mono fun v h => (K.scaled L h.1 h.2 hc).2.2.1, ⟨hD0, hD1⟩, hI⟩,
    fun Φ hΦ => ⟨⟨he, Or.inl hne⟩, ?_⟩⟩
  simp only [K.pow_neg_one]
  convert hΦ.const_mul ((P.pow e (k * r))⁻¹) using 1
  rw [hval, hfac.self_of_nhds, K.pow_int, K.pow_int, mul_zpow]
  generalize P.pow e (k * r) = E at hne ⊢
  field_simp

theorem rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_real : rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_01_01.PowerLaws.real

theorem rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts : rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsOffAllCuts .complex :=
  rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_01_01.PowerLaws.complex

theorem rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts

/-- The common power of `x` in 4 terms moves into the power of `e x`. -/
theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (L : Toolkit.PowerLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.body rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.result
      rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.integrals := by
  intro env hcs t hF
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "p")) (by simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting])
  have hc := hcs (.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)))
    (by simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting])
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc hk
  simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "u" = u, env "e" = e, env "m" = m, env "a" = a, env "r" = r, env "p" = p, env "b" = b, env "s" = s, env "c" = c, env "t" = t', env "d" = d, env "q" = q at *
  subst hk
  replace hc : (∃ j : ℤ, (k : 𝕜) * r = j) ∨ I.lt 0 e :=
    hc.imp (fun ⟨j, hj⟩ => ⟨j, (I.toInt?_eq _ _).1 hj⟩) id
  obtain ⟨hX, ⟨⟨⟨hR, hS0⟩, hS1⟩, hS2⟩, hB⟩ := hF
  obtain ⟨hD0, hE0⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (s + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v s = P.pow v r * P.pow v (s + -r) :=
    ⟨(hR.and hS0).mono fun v h => (K.pow_eq_pow_mul_pow_sub L h.1 h.2).1,
      (hR.and hS0).mono fun v h => (K.pow_eq_pow_mul_pow_sub L h.1 h.2).2⟩
  obtain ⟨hD1, hE1⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (t' + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v t' = P.pow v r * P.pow v (t' + -r) :=
    ⟨(hR.and hS1).mono fun v h => (K.pow_eq_pow_mul_pow_sub L h.1 h.2).1,
      (hR.and hS1).mono fun v h => (K.pow_eq_pow_mul_pow_sub L h.1 h.2).2⟩
  obtain ⟨hD2, hE2⟩ : (∀ᶠ v in 𝓝 t, P.powDefined v (q + -r)) ∧
      ∀ᶠ v in 𝓝 t, P.pow v q = P.pow v r * P.pow v (q + -r) :=
    ⟨(hR.and hS2).mono fun v h => (K.pow_eq_pow_mul_pow_sub L h.1 h.2).1,
      (hR.and hS2).mono fun v h => (K.pow_eq_pow_mul_pow_sub L h.1 h.2).2⟩
  have hfac : ∀ᶠ v in 𝓝 t, a * P.pow v r + b * P.pow v s + c * P.pow v t' + d * P.pow v q =
      P.pow v r * (a + b * P.pow v (s + -r) + c * P.pow v (t' + -r) + d * P.pow v (q + -r)) := by
    filter_upwards [hE0, hE1, hE2] with v h0 h1 h2
    rw [h0, h1, h2]; ring
  have hI : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * P.pow v (s + -r) + c * P.pow v (t' + -r) + d * P.pow v (q + -r)) (k : 𝕜) := by
    filter_upwards [hB, hfac] with v hv h
    exact K.int_defined _ k (right_ne_zero_of_mul (h ▸ K.ne_zero _ _ hv))
  obtain ⟨he, hne, -, hval⟩ := K.scaled L hX.self_of_nhds hR.self_of_nhds hc
  refine ⟨⟨(hX.and hR).mono fun v h => (K.scaled L h.1 h.2 hc).2.2.1, ⟨⟨hD0, hD1⟩, hD2⟩, hI⟩,
    fun Φ hΦ => ⟨⟨he, Or.inl hne⟩, ?_⟩⟩
  simp only [K.pow_neg_one]
  convert hΦ.const_mul ((P.pow e (k * r))⁻¹) using 1
  rw [hval, hfac.self_of_nhds, K.pow_int, K.pow_int, mul_zpow]
  generalize P.pow e (k * r) = E at hne ⊢
  field_simp

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_real : rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_01_01.PowerLaws.real

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts : rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsOffAllCuts .complex :=
  rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_01_01.PowerLaws.complex

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts

end

/-! Rules that only undo a linear substitution. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_holds_complex_integer_exponents : rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting, rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_holds_off_all_cuts : rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting.HoldsOffAllCuts .complex :=
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting, rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_holds_complex : rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_holds_real : rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting, rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_holds_real_integer_exponents : rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting, rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting])
      have h1 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_real_integer_exponents
