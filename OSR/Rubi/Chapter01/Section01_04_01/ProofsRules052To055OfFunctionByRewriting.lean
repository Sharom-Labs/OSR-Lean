module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Toolkit.WeightedRecurrence
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.MiscellaneousAlgebraic
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate : CalculusRule := {rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting with
  id := rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting.id ++ "Nondegenerate", conditions := [.int (.var "q"), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))] ++ [.ne (.var "b") (.int 0)]}

def rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate : CalculusRule := {rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting with
  id := rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting.id ++ "Nondegenerate", conditions := [.int (.var "q"), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))] ++ [.ne (.var "b") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.body rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at rel
  have guard := gs rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn] at source
  have vq := (I.toInt?_eq _ _).1 hq
  have dblq : I.toInt? (2*env "q")=some (2*jq) := (I.toInt?_eq _ _).2 (by rw [vq];push_cast;ring)
  project [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn,dblq] at source ⊢
  have dep := linear_eq_ratio_mul_linear (env "a") (env "b") (env "c") (env "d") (z^jn) guard rel
  have poweq := congrArg (fun y : K => y^jq) dep
  simp only [mul_zpow] at poweq
  have tw := zpow_two_mul_eq_sq (env "a"+env "b"*z^jn) jq
  have den : jq<0 → env "d"≠0 := by
    intro neg zero
    rw [zero,zero_mul,zero_mul] at dep
    grind
  have num : jq<0 → env "a"+env "b"*z^jn≠0 := by grind
  have shifted : 2*jq<0 → env "a"+env "b"*z^jn≠0 := fun h => num (by omega)
  have eqn : env "e"*(env "a"+env "b"*z^jn)^jq*(env "c"+env "d"*z^jn)^jq =
      env "e"*(env "d"*(env "b")⁻¹)^jq*(env "a"+env "b"*z^jn)^(2*jq) := by
    rw [tw,dep,mul_zpow]
    ring
  grind

theorem rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.body rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at rel
  have guard := gs rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp] at source
  rcases hq : I.toInt? (env "q") with _|jq
  · project [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  project [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate,rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hq,hn,dbln] at source ⊢
  have fact := linear_mul_linear_of_cross_sum_zero (env "a") (env "b") (env "c") (env "d") (z^jn) guard rel
  rw [←zpow_two_mul_eq_sq] at fact
  have powers := mul_zpow (env "a"+env "b"*z^jn) (env "c"+env "d"*z^jn) jq
  rw [fact] at powers
  have nz : jq<0 → -(env "a")^2*env "d"*(env "b")⁻¹ + env "b"*env "d"*z^(2*jn)≠0 := by
    intro neg
    rw [←fact]
    exact mul_ne_zero (by grind) (by grind)
  have eqn : env "e"*(env "a"+env "b"*z^jn)^jq*(env "c"+env "d"*z^jn)^jq =
      env "e"*(-(env "a")^2*env "d"*(env "b")⁻¹ + env "b"*env "d"*z^(2*jn))^jq := by rw [powers];ring
  grind

theorem rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.conditions rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.body rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  clear gs
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp] at source
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  have dbln : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  project [rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,hn,dbln] at source ⊢
  have fact := const_mul_linear_mul_linear_eq_quadratic (env "a") (env "b") (env "c") (env "d") (env "e") (z^jn)
  rw [←zpow_two_mul_eq_sq] at fact
  rw [←fact]
  grind

theorem rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_real_integer_exponents : rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_complex_integer_exponents : rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting _root_.OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting _root_.OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting
  _root_.OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting _root_.OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting _root_.OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #52: `c + d x^n = (d / b) (a + b x^n)` when `b c = a d`, inside a power. -/
theorem rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.body
      rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.result rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "u" = u at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, hrel, hb⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have e2 (x : 𝕜) : P.pow x (2 * (k : 𝕜)) = x ^ (2 * k) := by exact_mod_cast K.pow_int x (2 * k)
  simp only [K.pow_int, e2] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, hE⟩ := hF
  have hC1 (y : 𝕜) : c + d * y = d * b⁻¹ * (a + b * y) := by
    field_simp
    linear_combination hrel
  have hd := left_ne_zero_of_mul (hC1 _ ▸ K.ne_zero _ _ hC.self_of_nhds)
  have hs (y : 𝕜) : e * (d * b⁻¹) ^ k * (a + b * y) ^ (2 * k) =
      e * (a + b * y) ^ k * (c + d * y) ^ k := by
    rw [hC1, mul_zpow _ (a + b * y), two_mul, zpow_add' (by
      by_cases h : k = 0
      · simp [h]
      · exact Or.inr (by omega))]
    ring
  have hA2 := hA.mono fun x h => K.int_defined _ (2 * k) (K.ne_zero _ _ h)
  push_cast at hA2
  simp only [hs]
  exact ⟨⟨⟨⟨Or.inl hb, K.int_defined _ k hd⟩, hN, hA2⟩, hE⟩, fun Φ h1 => h1⟩

theorem rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_off_all_cuts : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_complex : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- #53: `(a + b x^n) (c + d x^n) = -a^2 d / b + b d x^(2 n)` when `b c = -a d`, inside a power. -/
theorem rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.conditions rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.body
      rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.result rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "u" = u at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, hrel, hb⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  simp only [K.pow_int] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, hE⟩ := hF
  have hs (x : 𝕜) (hx : P.powDefined x n) : -(a ^ 2 * d * b⁻¹) + b * d * P.pow x (2 * n) =
      (a + b * P.pow x n) * (c + d * P.pow x n) := by
    rw [(Toolkit.pow_two_mul_eq_sq combine hx).2]
    field_simp
    linear_combination (-a - b * P.pow x n) * hrel
  have hD := (hN.and (hA.and hC)).mono fun x h => (hs x h.1).symm ▸ K.int_defined _ k
    (mul_ne_zero (K.ne_zero _ _ h.2.1) (K.ne_zero _ _ h.2.2))
  have hG := (hN.and hE).mono fun x h => show P.powDefined
      (e * (-(a ^ 2 * d * b⁻¹) + b * d * P.pow x (2 * n)) ^ k) p by
    rw [hs x h.1, mul_zpow, ← mul_assoc]
    exact h.2
  refine ⟨⟨⟨⟨Or.inl hb, hN.mono fun x h => (Toolkit.pow_two_mul_eq_sq combine h).1⟩, hD⟩, hG⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [hs t hN.self_of_nhds, mul_zpow, ← mul_assoc e]

theorem rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_off_all_cuts : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_complex : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- #55: the product of two binomials is expanded inside a power. -/
theorem rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.conditions rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.body
      rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.result rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.integrals := by
  intro env _ t hF
  simp [rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "u" = u at *
  obtain ⟨hN, hE⟩ := hF
  have hs (x : 𝕜) (hx : P.powDefined x n) :
      a * c * e + (b * c + a * d) * e * P.pow x n + b * d * e * P.pow x (2 * n) =
        e * (a + b * P.pow x n) * (c + d * P.pow x n) := by
    rw [(Toolkit.pow_two_mul_eq_sq combine hx).2]
    ring
  refine ⟨⟨⟨hN, hN.mono fun x h => (Toolkit.pow_two_mul_eq_sq combine h).1⟩, (hN.and hE).mono fun x h =>
    (hs x h.1).symm ▸ h.2⟩, fun Φ h1 => ?_⟩
  rwa [hs t hN.self_of_nhds] at h1

theorem rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_real : rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.HoldsForAllExponents .real :=
  rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_off_all_cuts : rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.HoldsOffAllCuts .complex :=
  rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_complex : rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule055FunctionTimesPowerOfTwoBinomialsRewriting_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_off_all_cuts : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting.HoldsOffAllCuts .complex :=
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_complex : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_off_all_cuts

theorem OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_real : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_off_all_cuts : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting.HoldsOffAllCuts .complex :=
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_complex : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_off_all_cuts

theorem OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_real : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting, rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents
