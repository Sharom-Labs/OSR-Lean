module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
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

def rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate : CalculusRule := {rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting with
  id := rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.id ++ "Nondegenerate", conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))] ++ [.ne (.var "d") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.conditions rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.body (.var "u") _root_.OSR.Toolkit.powerPOfBTimesEOverD := by
  intro env gs z w source
  have im : I.toInt? (-1:K) = some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have rel := gs rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  have hd := gs rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate,rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Condition.Holds,Defined,eval] at rel hd
  rcases hn : I.toInt? (env "n") with _|jn
  · project [assignmentWithUAndX,rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate,rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,hn,im] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [assignmentWithUAndX,rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate,rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,hp,hn,im] at source
  project [assignmentWithUAndX,rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate,rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,_root_.OSR.Toolkit.powerPOfBTimesEOverD,Defined,eval,hn,hp,im] at source ⊢
  have den : env "c"+env "d"*z^jn≠0 := by grind
  have ratio : env "e"*(env "a"+env "b"*z^jn)*(env "c"+env "d"*z^jn)⁻¹ =
      env "b"*env "e"*(env "d")⁻¹ := by
    exact linear_div_linear_eq_const_of_proportional rel hd den
  have nz : jp<0 → env "b"*env "e"*(env "d")⁻¹≠0 := by
    intro neg
    rw [← ratio]
    exact mul_ne_zero (mul_ne_zero (by grind) (by grind)) (inv_ne_zero den)
  rw [ratio]
  simp_all [mul_comm]

theorem rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_real_integer_exponents : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.Holds .real :=
  scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.powerPOfBTimesEOverD) (by decide) (rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_complex_integer_exponents : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.Holds .complex :=
  scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.powerPOfBTimesEOverD) (by decide) (rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.conditions rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.body rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.integrals[0].2 (.int 1) := by
  intro env _ z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  rcases hn : I.toInt? (env "n") with _|jn
  · project [assignmentWithUAndX,rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,hn,im] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [assignmentWithUAndX,rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,hp,hn,im] at source
  project [assignmentWithUAndX,rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,Defined,eval,hn,hp,im] at source ⊢
  have den : env "c"+env "d"*z^jn≠0 := by grind
  have expand : env "e"*(env "a"+env "b"*z^jn) =
      env "a"*env "e"+env "b"*env "e"*z^jn := by ring
  have num : jp<0 → env "a"*env "e"+env "b"*env "e"*z^jn≠0 := by
    intro neg
    rw [←expand]
    exact mul_ne_zero (by grind) (by grind)
  have dn := zpow_ne_zero jp den
  rw [expand,mul_zpow,inv_zpow]
  grind

theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_holds_real_integer_exponents : rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_holds_complex_integer_exponents : rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting _root_.OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting _root_.OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting
  _root_.OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting _root_.OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting _root_.OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #56: `(a + b x^n) / (c + d x^n) = b / d` when `b c = a d`, inside a power. -/
theorem rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.conditions rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.body
      rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.result rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "u" = u at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, hd⟩ := hcs
  obtain ⟨⟨-, hC⟩, hE⟩ := hF
  have hC0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hC.self_of_nhds
  have hs : e * (a + b * P.pow t n) * (c + d * P.pow t n)⁻¹ = b * e * d⁻¹ := by
    have key : a + b * P.pow t n = b * d⁻¹ * (c + d * P.pow t n) := by
      field_simp
      linear_combination -hrel
    rw [key]
    field_simp
  have hE := hE.self_of_nhds
  rw [hs] at hE ⊢
  intro Φ h1
  refine ⟨⟨Or.inl hd, hE⟩, ?_⟩
  convert h1.const_mul (P.pow (b * e * d⁻¹) p) using 1
  ring

theorem rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_real : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_off_all_cuts : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_complex : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_off_all_cuts

/-- #57: at `b = c = d = e = n = 1`, `p = 1/2`, `a = u = 0` and `x = -2` the integrand contains
`(x / (1 + x))^(1/2)`, a power of `2`, but the integral contains `x^(1/2)`. -/
theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_not_holds_real : ¬rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "p" then 1 / 2 else if s = "a" ∨ s = "u" then 0 else 1
  have hcs : ∀ c ∈ rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real]
  have hF : ∀ᶠ v in 𝓝 (-2 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.body := by
    have hn : ∀ᶠ x in 𝓝 (-2 : ℝ), x ≠ 0 ∧ 1 + x ≠ 0 :=
      (continuousAt_id.eventually_ne (by norm_num)).and
        ((continuousAt_const.add continuousAt_id).eventually_ne (by norm_num))
    simp only [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
      Function.update]
    simp
    refine ⟨⟨hn.mono fun x h => Or.inr ⟨h.1, 1, by simp⟩, hn.mono fun x h =>
      Or.inr (Or.inr ⟨h.2, -1, by simp⟩)⟩, ?_⟩
    filter_upwards [Iio_mem_nhds (show (-2 : ℝ) < -1 by norm_num)] with x hx
    have hx : x < -1 := hx
    have h1 : (1 + x)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
    rw [← Real.rpow_neg_one] at h1
    exact Or.inl (mul_pos_of_neg_of_neg (by linarith) h1)
  have hI := ((h env hcs (-2) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
    Function.update] at hI
  have hk := Toolkit.not_intCast_of_not_dvd (𝕜 := ℝ) (x := 2⁻¹) 1 2 (by norm_num) (by norm_num)
  exact hI.1.2.elim (by norm_num) hk

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_not_holds_complex : ¬rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "p" then 1 / 2 else if s = "a" ∨ s = "u" then 0 else 1
  have hcs : ∀ c ∈ rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex]
  have hF : ∀ᶠ v in 𝓝 (-2 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.body := by
    have hn : ∀ᶠ x in 𝓝 (-2 : ℂ), x ≠ 0 ∧ 1 + x ≠ 0 :=
      (continuousAt_id.eventually_ne (by norm_num)).and
        ((continuousAt_const.add continuousAt_id).eventually_ne (by norm_num))
    simp only [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    simp
    refine ⟨⟨hn.mono fun x h => Or.inr ⟨h.1, 1, by simp⟩, hn.mono fun x h =>
      Or.inr (Or.inr ⟨h.2, -1, by simp⟩)⟩, ?_⟩
    have hc : ContinuousAt (fun x : ℂ => x * (1 + x)⁻¹) (-2) :=
      continuousAt_id.mul ((continuousAt_const.add continuousAt_id).inv₀ (by norm_num))
    filter_upwards [hc.eventually (Complex.isOpen_slitPlane.eventually_mem (by norm_num))] with x hx
    rw [← Complex.cpow_neg_one] at hx
    exact Or.inl hx
  have hI := ((h env hcs (-2) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
    Function.update] at hI
  have hk := Toolkit.not_intCast_of_not_dvd (𝕜 := ℂ) (x := 2⁻¹) 1 2 (by norm_num) (by norm_num)
  exact hI.1.2.elim (by simp [Complex.mem_slitPlane_iff]) hk

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_holds_complex_integer_exponents : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_holds_off_all_cuts : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.HoldsOffAllCuts .complex :=
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_holds_complex : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_holds_off_all_cuts

theorem OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_holds_real : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_holds_real_integer_exponents : rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate) rfl []
    (by simp [rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate]) (by simp)
    rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewritingNondegenerate_holds_real_integer_exponents
