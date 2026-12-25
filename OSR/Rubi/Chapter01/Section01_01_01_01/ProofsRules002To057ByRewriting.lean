module

public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.General
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.LinearSplitRules
import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.Rubi.Chapter01.Section01_01_01_01.Lemmas
import OSR.Toolkit.BranchCutOpenMap
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting` in the extension, for any power reading. -/
theorem rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.conditions rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.body
      rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.result rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "j" = j, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨rfl, rfl⟩ := hcs
  simp only [zero_add] at *
  exact ⟨hF, fun Φ h1 => h1⟩

theorem rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_real : rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real

theorem rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_complex : rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.FractionalPower.ConditionHoldsWithPowers _root_.OSR.FractionalPower.DefinedWithPowers _root_.OSR.FractionalPower.evalWithPowers _root_.OSR.FractionalPower.PowerExtension.real _root_.OSR.FractionalPower.PowerExtension.complex _root_.OSR.FieldInterpretation.real
  _root_.OSR.FieldInterpretation.complex Function.update _root_.OSR.Toolkit.variableTimesPowerMOfF _root_.OSR.Toolkit.xPowerTimesPowerPOfTrinomialInXPowerN
  _root_.OSR.Toolkit.powerPOfTrinomialInXPowerN _root_.OSR.Toolkit.xPower _root_.OSR.Toolkit.mPlusNExpression

/-- Release 1.1.1.1 #26: at `n = 2`, `p = 1/4`, all other constants `1` and `x = -1` the integrand
is defined, but the integral contains `x^(1/2)`. -/
theorem rubi01_01_01_01Rule026XPowerRewriting_not_holds_real : ¬rubi01_01_01_01Rule026XPowerRewriting.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "p" then 1/4 else if s = "n" then 2 else 1
  have hcs : ∀ c ∈ rubi01_01_01_01Rule026XPowerRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_01_01_01Rule026XPowerRewriting, env]
    exact fun k hk => Section01.not_int_of_int_mul_eq_of_not_dvd 1 4 (by norm_num) (by norm_num) ⟨k, (intValue?_eq_some_iff _ _).1 hk⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_01_01_01Rule026XPowerRewriting.body := by
    simp [rubi01_01_01_01Rule026XPowerRewriting, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩,
      hne.mono fun x hx => Or.inl (sq_pos_of_ne_zero hx)⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_01_01Rule026XPowerRewriting, env] at hI
  exact hI.elim (by norm_num) (Section01.not_int_of_int_mul_eq_of_not_dvd (1) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rubi01_01_01_01Rule026XPowerRewriting_not_holds_complex : ¬rubi01_01_01_01Rule026XPowerRewriting.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "p" then 1/4 else if s = "n" then 2 else 1
  have hcs : ∀ c ∈ rubi01_01_01_01Rule026XPowerRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex
      env c := by
    simp [rubi01_01_01_01Rule026XPowerRewriting, env]
    exact fun k hk => Section01.not_int_of_int_mul_eq_of_not_dvd 1 4 (by norm_num) (by norm_num) ⟨k, (intValue?_eq_some_iff _ _).1 hk⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_01_01Rule026XPowerRewriting.body := by
    simp [rubi01_01_01_01Rule026XPowerRewriting, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩,
      Section01_01_01_01.eventually_sq_mem_slitPlane_near_neg_one.mono fun x hx => Or.inl hx⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_01_01Rule026XPowerRewriting, env] at hI
  exact hI.elim Section01.neg_one_not_mem_slitPlane (Section01.not_int_of_int_mul_eq_of_not_dvd (1) 2 (by norm_num) (by norm_num))

end

section
open OSR OSR.Calculus Filter Topology

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_01_01Rule015OneOverXClosedForm_not_holds_real_integer_exponents : ¬ rubi01_01_01_01Rule015OneOverXClosedForm.Holds .real := by
  intro valid
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have src : ∀ᶠ z : ℝ in 𝓝 (-1), Defined FieldInterpretation.real (Function.update (fun _ => 1) "x" z) rubi01_01_01_01Rule015OneOverXClosedForm.body := by
    filter_upwards [eventually_ne_nhds (show (-1:ℝ)≠0 by norm_num)] with z hz
    norm_num [rubi01_01_01_01Rule015OneOverXClosedForm,Defined,eval,FieldInterpretation.real,im,hz]
  have bad := (valid (fun _ => 1) (by simp [rubi01_01_01_01Rule015OneOverXClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real]) (-1) src).1.self_of_nhds
  norm_num [rubi01_01_01_01Rule015OneOverXClosedForm,Defined,eval,FieldInterpretation.real] at bad

end

section
open OSR OSR.Calculus Filter Topology

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_01_01Rule015OneOverXClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_01_01Rule015OneOverXClosedForm.Holds .complex := by
  intro valid
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have src : ∀ᶠ z : ℂ in 𝓝 (-1), Defined FieldInterpretation.complex (Function.update (fun _ => 1) "x" z) rubi01_01_01_01Rule015OneOverXClosedForm.body := by
    filter_upwards [eventually_ne_nhds (show (-1:ℂ)≠0 by norm_num)] with z hz
    norm_num [rubi01_01_01_01Rule015OneOverXClosedForm,Defined,eval,FieldInterpretation.complex,im,hz]
  have cont := ((valid (fun _ => 1) (by simp [rubi01_01_01_01Rule015OneOverXClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex]) (-1) src).2).continuousAt
  have bad := Section01_01_01_01.not_continuousAt_log_of_neg_real_value (hasStrictDerivAt_id (-1:ℂ)) one_ne_zero (by norm_num) (by norm_num)
  apply bad
  simpa [rubi01_01_01_01Rule015OneOverXClosedForm,eval,FieldInterpretation.complex] using cont

end

section
open OSR OSR.Calculus Filter Topology

def rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate : CalculusRule := {rubi01_01_01_01Rule023LinearPowerClosedForm with
  id := rubi01_01_01_01Rule023LinearPowerClosedForm.id++"Nondegenerate"
  conditions := [.ne (.var "m") (.int (-1))]++[.ne (.var "b") (.int 0)]}

theorem rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_of_laws_integer_exponents {K : Type} [NontriviallyNormedField K]  (I : FieldInterpretation K) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.conditions rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.body rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.result := by
  intro env guards t source
  have b0 : env "b"≠0 := by
    have H := (guards (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate,rubi01_01_01_01Rule023LinearPowerClosedForm])).2.2
    simpa [eval] using H
  have pm : env "m"≠ -1 := by
    have H := (guards (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate,rubi01_01_01_01Rule023LinearPowerClosedForm])).2.2
    simpa [eval] using H
  have m1 : env "m"+1 ≠0 := by intro h;apply pm;linear_combination h
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  rcases hk : I.toInt? (env "m") with _|k
  · have H := source.self_of_nhds
    simp [rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate,rubi01_01_01_01Rule023LinearPowerClosedForm,Defined,eval,hk] at H
  have km := (I.toInt?_eq _ _).1 hk
  have k1 : I.toInt? (env "m"+1)=some (k+1) := (I.toInt?_eq _ _).2 (by rw [km];push_cast;ring)
  let U (z:K) := env "a"+env "b"*z
  let D := env "b"*(env "m"+1)
  have dn : D≠0 := mul_ne_zero b0 m1
  have hd (z:K) (h : Defined I (Function.update env "x" z) rubi01_01_01_01Rule023LinearPowerClosedForm.body) : k<0 → U z≠0 := by
    simpa [rubi01_01_01_01Rule023LinearPowerClosedForm,Defined,eval,hk,U] using h
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have nn (h:k+1<0) := hd z hz (by omega)
    simp [rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate,rubi01_01_01_01Rule023LinearPowerClosedForm,Defined,eval,im,k1,b0,m1]
    exact nn
  · have ht : U t≠0 ∨ 0≤k+1 := by
      by_cases h : k+1<0
      · exact Or.inl (hd t source.self_of_nhds (by omega))
      · exact Or.inr (by omega)
    have du : HasDerivAt U (env "b") t := by simpa [U] using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
    have der := (((hasDerivAt_zpow (k+1) (U t) ht).comp t du).const_mul (env "c")).mul_const D⁻¹
    simp [rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate,rubi01_01_01_01Rule023LinearPowerClosedForm,eval,k1,im,hk,-mul_inv_rev]
    apply der.congr_deriv
    rw [add_sub_cancel_right]
    push_cast
    dsimp only [D,U]
    rw [←km]
    field_simp

theorem rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.Holds .real := rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.Holds .complex := rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- The power interpreter covers integer m. This checks the unchanged source
AST in the supported fragment, including t=0 when its powers are defined. -/
theorem rubi01_01_01_01Rule016XPowerClosedForm_holds_of_laws_integer_exponents (I : FieldInterpretation K) : AntiderivativeHoldsUnderConditions I "x"
    rubi01_01_01_01Rule016XPowerClosedForm.conditions rubi01_01_01_01Rule016XPowerClosedForm.body rubi01_01_01_01Rule016XPowerClosedForm.result := by
  intro env guards t source
  have hm : env "m" ≠ -1 := by
    have H := (guards (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_01_01Rule016XPowerClosedForm])).2.2
    simpa [eval] using H
  rcases hk : I.toInt? (env "m") with _|k
  · have H := source.self_of_nhds
    simp [rubi01_01_01_01Rule016XPowerClosedForm,Defined,eval,hk] at H
  have hmk := (I.toInt?_eq _ _).1 hk
  have hk1 : I.toInt? (env "m"+1)=some (k+1) := (I.toInt?_eq _ _).2 (by rw [hmk];push_cast;ring)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have nz : env "m"+1 ≠0 := by intro h;apply hm;linear_combination h
  have da (z:K) (hs : Defined I (Function.update env "x" z) rubi01_01_01_01Rule016XPowerClosedForm.body) : k<0 → z≠0 := by
    simpa [rubi01_01_01_01Rule016XPowerClosedForm,Defined,eval,hk] using hs
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hs
    simpa [rubi01_01_01_01Rule016XPowerClosedForm,Defined,eval,hk1,im,nz] using (show k+1<0 → z≠0 from fun h => da z hs (by omega))
  · have ht : t ≠0 ∨ 0≤k+1 := by
      by_cases h : k+1<0
      · exact Or.inl (da t source.self_of_nhds (by omega))
      · exact Or.inr (by omega)
    have D := ((hasDerivAt_zpow (k+1) t ht).const_mul (env "a")).mul_const (env "m"+1)⁻¹
    simp [rubi01_01_01_01Rule016XPowerClosedForm,eval,hk,hk1,im]
    apply D.congr_deriv
    rw [add_sub_cancel_right]
    push_cast
    rw [←hmk]
    field_simp

theorem rubi01_01_01_01Rule016XPowerClosedForm_holds_real_integer_exponents : rubi01_01_01_01Rule016XPowerClosedForm.Holds .real := rubi01_01_01_01Rule016XPowerClosedForm_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_01Rule016XPowerClosedForm_holds_complex_integer_exponents : rubi01_01_01_01Rule016XPowerClosedForm.Holds .complex := rubi01_01_01_01Rule016XPowerClosedForm_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.conditions rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.body rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.conditions[0]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting,Condition.Holds,Defined,eval] at zero
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p") <;>
    project [rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting, assignmentWithUAndX, Defined, eval, hn, hp, zero] at source ⊢
  all_goals tauto

theorem rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_real_integer_exponents : rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_complex_integer_exponents : rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_weightedRecurrenceStep _)

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.conditions rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.body rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.conditions[0]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting,Condition.Holds,Defined,eval] at zero
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p") <;>
    project [rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting, assignmentWithUAndX, Defined, eval, hn, hp, zero] at source ⊢
  all_goals tauto

theorem rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_real_integer_exponents : rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_complex_integer_exponents : rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_weightedRecurrenceStep _)

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.conditions rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.body rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.conditions[1]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting,Condition.Holds,Defined,eval] at zero
  have twice := gs (rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.conditions[0]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting,Condition.Holds,Defined,eval] at twice
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p")  <;> cases hj : I.toInt? (2*env "n") <;>
    project [rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting, assignmentWithUAndX, Defined, eval, hn, hp, zero, twice, hj] at source ⊢
  all_goals tauto

theorem rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.conditions rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.body rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.conditions[1]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting,Condition.Holds,Defined,eval] at zero
  have twice := gs (rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.conditions[0]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting,Condition.Holds,Defined,eval] at twice
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p")  <;> cases hj : I.toInt? (2*env "n") <;>
    project [rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting, assignmentWithUAndX, Defined, eval, hn, hp, zero, twice, hj] at source ⊢
  all_goals tauto

theorem rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.conditions rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.body rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.conditions[1]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting,Condition.Holds,Defined,eval] at zero
  have twice := gs (rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.conditions[0]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting,Condition.Holds,Defined,eval] at twice
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p")  <;> cases hj : I.toInt? (2*env "n") <;>
    project [rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting, assignmentWithUAndX, Defined, eval, hn, hp, zero, twice, hj] at source ⊢
  all_goals tauto

theorem rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

/-- At p=1/2, a=0, b=c=d=e=n=1 and x=-2, both printed
square-root arguments are negative, while the source ratio stays positive
on an open neighbourhood. This uses the ordinary partial real square root. -/
theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_sqrt_quotient_real_counterexample_numbers :
    (∀ x ∈ Set.Ioo (-3:ℝ) (-1), 0 < x/(1+x)) ∧
    ((-2:ℝ)/(1+(-2))=2) ∧ ¬∃ u v : ℝ, u^2 = -2 ∧ v^2 = -1 := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro x hx
    exact div_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hx.2])
  · rintro ⟨u,v,hu,_⟩
    nlinarith [sq_nonneg u]

end

section
open OSR OSR.Calculus

def rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate : CalculusRule := {rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting with
  id := rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting.id ++ "Nondegenerate", conditions := [.int (.var "m")] ++ [.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0))]}

def rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate : CalculusRule := {rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting with
  id := rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting.id ++ "Nondegenerate", conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int (2))) (.var "c")) (.app2 .mul (.pow (.var "a") (.int (2))) (.var "d"))) (.int (0)), .int (.var "m"), .int (.var "mm"), .eq (.app2 .add (.var "m") (.var "mm")) (.int (0))] ++ [.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0))]}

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

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.conditions rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.body rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i1 : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have doubled := gs rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,Condition.Holds] at doubled
  have rel := gs rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,Condition.Holds] at rel
  have negated := gs rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.conditions[4] (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,Condition.Holds] at negated
  have guard := gs rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.conditions[5] (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,Condition.Holds] at guard
  rcases hn : I.toInt? (env "n") with _|jn
  · project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,hn] at source
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hm : I.toInt? (env "m") with _|jm
  · project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,hn,hm] at source
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,hn,hm,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dbl : I.toInt? (env "n2")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [doubled,vn];push_cast;ring)
  have vn2 : I.toInt? (env "mm")=some (-jm) := (I.toInt?_eq _ _).2 (by push_cast; rw [←vm]; linear_combination negated)
  have dblm : I.toInt? (2*env "m")=some (2*jm) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  project [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate,rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,hn,hm,hp,dbl,vn2,dblm] at source ⊢
  have branch : env "a"≠0 ∨ jm=0 := by
    rcases guard with h|h
    · exact Or.inl h
    · right
      exact_mod_cast (show (jm:K)=0 by rw [←vm,h])
  rw [zpow_two_mul_eq_sq z jn] at source ⊢
  have fac := quadratic_binomial_eq_const_mul_conjugates (env "a") (env "b") (env "c") (env "d") (z^jn)
  obtain ⟨neg,nz,dom,val⟩ := zpow_neg_mul_zpow_of_factorization (env "a") (env "c") (env "a"+env "b"*z^jn) (env "a"+ -(env "b"*z^jn)) (env "c"+env "d"*(z^jn)^2) jm branch (fun ha=> fac ha rel) (by grind) (by grind)
  simp only [zpow_neg] at val
  have middle : env "v" * ((env "a"+env "b"*z^jn)^jm)⁻¹ * (env "c"+env "d"*(z^jn)^2)^jm =
      env "v"* (env "c")^jm *((env "a")^(2*jm))⁻¹ * (env "a"+ -(env "b"*z^jn))^jm := by
    linear_combination (env "v")*val
  have inner_ne (h : jp<0) :
      env "v"* (env "c")^jm *((env "a")^(2*jm))⁻¹ * (env "a"+ -(env "b"*z^jn))^jm ≠ 0 := by
    rw [←middle]
    obtain ⟨⟨hv,ha⟩,hq⟩ := source.2 h
    exact mul_ne_zero (mul_ne_zero hv (inv_ne_zero ha)) hq
  simp only [ne_eq,mul_eq_zero,not_or,inv_eq_zero] at inner_ne
  rw [middle]
  grind

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.HoldsIn I := by
  show AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.conditions rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.body rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.result
  refine antiderivative_holds_of_symbolic_derivative_on_open C _ _ ?_
  intro env hcs t hF
  have hb := hcs (.eq (.var "b") (.int 0)) (by simp [rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase])
  norm_num [Condition.Holds, Defined, eval] at hb
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase, Toolkit.linearExpression, Defined, eval, hm] at h
  norm_num [rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase, Toolkit.linearExpression, Defined, eval, hm, hb] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase, Toolkit.linearExpression, Toolkit.aPowerM, Defined, IsDifferentiable, derivativeExpr, eval, Expr.varList, hm, hb]
  all_goals grind -ring

theorem rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_real_integer_exponents : rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.Holds .real :=
  rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_complex_integer_exponents : rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.Holds .complex :=
  rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section01_01_01_01.string_a_ne_x : ("a" : String) ≠ "x" := by decide

/-- `∫ a = a x` in any interpretation. -/
theorem rubi01_01_01_01Rule030ConstantClosedForm_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) : AntiderivativeHolds I "x" rubi01_01_01_01Rule030ConstantClosedForm.body rubi01_01_01_01Rule030ConstantClosedForm.result := by
  intro env t _
  simp only [rubi01_01_01_01Rule030ConstantClosedForm, Defined, eval, Function.update_self, Function.update_apply, Section01_01_01_01.string_a_ne_x, ite_false,
    and_self, Filter.eventually_true, true_and]
  exact ((hasDerivAt_id' t).const_mul (env "a")).congr_deriv (mul_one _)

theorem rubi01_01_01_01Rule030ConstantClosedForm_holds_real_integer_exponents : rubi01_01_01_01Rule030ConstantClosedForm.Holds .real :=
  antiderivativeHoldsUnderConditions_nil.2 (rubi01_01_01_01Rule030ConstantClosedForm_holds_of_laws_integer_exponents FieldInterpretation.real)

theorem rubi01_01_01_01Rule030ConstantClosedForm_holds_complex_integer_exponents : rubi01_01_01_01Rule030ConstantClosedForm.Holds .complex :=
  antiderivativeHoldsUnderConditions_nil.2 (rubi01_01_01_01Rule030ConstantClosedForm_holds_of_laws_integer_exponents FieldInterpretation.complex)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- A zero constant term drops out of the binomial. -/
theorem rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.conditions rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.body rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.result
      rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  simp only [hcs, zero_add] at *
  exact ⟨hF, fun Φ h => h⟩

theorem rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_real : rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_complex : rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex

/-- A zero coefficient leaves a power of the constant term. -/
theorem rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.conditions rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.body rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.result
      rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  simp only [hcs, zero_mul, add_zero] at *
  exact ⟨hF.2.self_of_nhds, fun Φ h => h⟩

theorem rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_real : rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_complex : rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex

/-- A zero middle coefficient turns the trinomial into a binomial in `x ^ (2 n)`. -/
theorem rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.conditions rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.body rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.result
      rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  obtain ⟨hj, hb⟩ := hcs
  simp only [hj, hb, zero_mul, add_zero] at *
  exact ⟨⟨hF.1.2, hF.2⟩, fun Φ h => h⟩

theorem rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_real : rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_complex : rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex

/-- A zero leading coefficient turns the trinomial into a binomial in `x ^ n`. -/
theorem rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.conditions rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.body rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.result
      rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  obtain ⟨hj, hc⟩ := hcs
  simp only [hj, hc, zero_mul, add_zero] at *
  exact ⟨⟨hF.1.1, hF.2⟩, fun Φ h => h⟩

theorem rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_real : rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_complex : rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex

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

theorem rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_complex : rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The power rule with a constant factor. -/
theorem rubi01_01_01_01Rule016XPowerClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_01Rule016XPowerClosedForm.conditions rubi01_01_01_01Rule016XPowerClosedForm.body
      rubi01_01_01_01Rule016XPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule016XPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "m" = m at *
  have hm : m + 1 ≠ 0 := fun h => hcs (eq_neg_of_add_eq_zero_left h)
  refine ⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl hm⟩, ?_⟩
  convert ((K.hasDerivAt_pow_sub_one (K.defined_add_one hF.self_of_nhds)).const_mul a).mul_const
    (P.pow (m + 1) (-1)) using 1
  rw [K.pow_neg_one, add_sub_cancel_right]
  field_simp

theorem rubi01_01_01_01Rule016XPowerClosedForm_holds_real : rubi01_01_01_01Rule016XPowerClosedForm.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule016XPowerClosedForm_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_01Rule016XPowerClosedForm_holds_complex : rubi01_01_01_01Rule016XPowerClosedForm.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule016XPowerClosedForm_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The power rule for an affine base of nonzero slope. -/
theorem rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.conditions rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.body
      rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate, rubi01_01_01_01Rule023LinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  obtain ⟨hm', hb⟩ := hcs
  have hm : m + 1 ≠ 0 := fun h => hm' (eq_neg_of_add_eq_zero_left h)
  refine ⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hb, hm⟩⟩, ?_⟩
  convert ((K.hasDerivAt_affine_pow_sub_one (K.defined_add_one hF.self_of_nhds)).const_mul c).mul_const
    (P.pow (b * (m + 1)) (-1)) using 1
  rw [K.pow_neg_one, add_sub_cancel_right]
  field_simp

theorem rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_real : rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_complex : rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- With zero slope the base is constant, and so is its power. -/
theorem rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.conditions rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.body rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.result := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase, Toolkit.aPowerM, Toolkit.linearExpression, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  obtain ⟨-, hb⟩ := hcs
  simp only [hb, zero_mul, add_zero] at *
  refine ⟨hF.self_of_nhds, ?_⟩
  simpa using (hasDerivAt_id' t).mul_const (env "c" * P.pow (env "a") (env "m"))

theorem rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_real : rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_complex : rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex

theorem Section01_01_01_01.PowerLaws.real : Toolkit.PowerLaws FieldInterpretation.real PowerExtension.real where
  pow_ne u p h := by
    change u ^ p ≠ 0
    rcases h with h | ⟨h, k, rfl⟩
    · exact (Real.rpow_pos_of_pos h p).ne'
    · rw [Real.rpow_intCast]; exact zpow_ne_zero k h
  defined_mul_int u p k h := h.elim Or.inl fun ⟨hu, j, hj⟩ =>
    Or.inr ⟨hu, j * k, by rw [hj]; push_cast; ring⟩
  pow_mul_int u p k h := by
    change u ^ (p * (k : ℝ)) = (u ^ p) ^ k
    rcases h with h | ⟨h, j, rfl⟩
    · rw [Real.rpow_mul h.le, Real.rpow_intCast]
    · rw [← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, zpow_mul]
  defined_add u p q h h' := by
    rcases h with h | ⟨h, j, rfl⟩
    · exact Or.inl h
    rcases h' with h' | ⟨-, k, rfl⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h, j + k, by push_cast; ring⟩
  pow_add u p q h h' := by
    change u ^ (p + q) = u ^ p * u ^ q
    rcases h with h | ⟨h, j, rfl⟩
    · exact Real.rpow_add h p q
    rcases h' with h' | ⟨-, k, rfl⟩
    · exact Real.rpow_add h' _ _
    · rw [Real.rpow_add_intCast h, Real.rpow_intCast, Real.rpow_intCast]
  pos_defined e q h := Or.inl h
  pos_mul_defined e u q he h := h.elim (fun h => Or.inl (mul_pos he h))
    fun ⟨hu, hk⟩ => Or.inr ⟨mul_ne_zero (ne_of_gt he) hu, hk⟩
  pos_mul_pow e u q he h := by
    change (e * u) ^ q = e ^ q * u ^ q
    rcases h with h | ⟨h, j, rfl⟩
    · exact Real.mul_rpow (le_of_lt he) h.le
    · rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]

theorem Section01_01_01_01.PowerLaws.complex : Toolkit.PowerLaws FieldInterpretation.complex PowerExtension.complex where
  pow_ne u p h := by
    change u ^ p ≠ 0
    have hu : u ≠ 0 := PowerDerivativeLaws.complex.ne_zero u p h
    rw [Complex.cpow_def_of_ne_zero hu]; exact Complex.exp_ne_zero _
  defined_mul_int u p k h := h.elim Or.inl fun ⟨hu, j, hj⟩ =>
    Or.inr ⟨hu, j * k, by rw [hj]; push_cast; ring⟩
  pow_mul_int u p k _ := Complex.cpow_mul_int u p k
  defined_add u p q h h' := by
    rcases h with h | ⟨h, j, rfl⟩
    · exact Or.inl h
    rcases h' with h' | ⟨-, k, rfl⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h, j + k, by push_cast; ring⟩
  pow_add u p q h _ := Complex.cpow_add p q (PowerDerivativeLaws.complex.ne_zero u p h)
  pos_defined e q h := by
    obtain ⟨r, hr, rfl⟩ := Toolkit.exists_real_pos_eq_of_complex_pos h
    exact Or.inl (Complex.ofReal_mem_slitPlane.2 hr)
  pos_mul_defined e u q he h := by
    obtain ⟨r, hr, rfl⟩ := Toolkit.exists_real_pos_eq_of_complex_pos he
    rcases h with h | ⟨h, hk⟩
    · refine Or.inl ?_
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simpa [hr, hr.ne'] using h
    · exact Or.inr ⟨mul_ne_zero (by exact_mod_cast hr.ne') h, hk⟩
  pos_mul_pow e u q he h := by
    obtain ⟨r, hr, rfl⟩ := Toolkit.exists_real_pos_eq_of_complex_pos he
    have hu : u ≠ 0 := PowerDerivativeLaws.complex.ne_zero u q h
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    change ((r : ℂ) * u) ^ q = (r : ℂ) ^ q * u ^ q
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr' hu), Complex.cpow_def_of_ne_zero hr',
      Complex.cpow_def_of_ne_zero hu, Complex.log_ofReal_mul hr hu, ← Complex.exp_add,
      Complex.ofReal_log hr.le, add_mul]

/-- A power of `a / x` with a non-integer exponent. -/
theorem rubi01_01_01_01Rule025XPowerClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_01Rule025XPowerClosedForm.conditions rubi01_01_01_01Rule025XPowerClosedForm.body rubi01_01_01_01Rule025XPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule025XPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "p" = p at *
  have hp : p + -1 ≠ 0 := by
    intro h
    exact hcs 1 (by rw [eq_neg_of_add_eq_zero_left h]; simp)
  obtain ⟨hx, hA⟩ := hF
  simp only [K.pow_neg_one] at *
  have ht : t ≠ 0 := by
    have := K.ne_zero _ _ hA.self_of_nhds
    exact fun h => this (by simp [h])
  refine ⟨⟨⟨hx, hA.mono fun v hv => K.defined_add_neg_one hv⟩, Or.inl hp⟩, ?_⟩
  have hA0 := hA.self_of_nhds
  have hu := K.ne_zero _ _ hA0
  convert ((K.hasDerivAt_comp_div (f := fun v => a * v⁻¹) (K.defined_add_neg_one hA0)
    ((hasDerivAt_inv ht).const_mul a)).const_mul (-a)).mul_const ((p + -1)⁻¹) using 1
  · funext v; ring
  rw [K.pow_add_neg_one p hu]
  have ha : a ≠ 0 := left_ne_zero_of_mul hu
  field_simp

theorem rubi01_01_01_01Rule025XPowerClosedForm_holds_real : rubi01_01_01_01Rule025XPowerClosedForm.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule025XPowerClosedForm_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_01Rule025XPowerClosedForm_holds_complex : rubi01_01_01_01Rule025XPowerClosedForm.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule025XPowerClosedForm_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Substitution `u = x ^ n` when `(m + 1) / n` is an integer. -/
theorem rubi01_01_01_01Rule027TwoXPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (L : Toolkit.PowerLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_01Rule027TwoXPowersSubstitution.conditions rubi01_01_01_01Rule027TwoXPowersSubstitution.body rubi01_01_01_01Rule027TwoXPowersSubstitution.result
      rubi01_01_01_01Rule027TwoXPowersSubstitution.integrals rubi01_01_01_01Rule027TwoXPowersSubstitution.substs := by
  intro env hcs t hF
  have hc := hcs _ (List.mem_singleton.2 rfl)
  obtain ⟨hd, k, hk⟩ := hc
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [DefinedWithPowers, evalWithPowers] at hd hk
  simp [rubi01_01_01_01Rule027TwoXPowersSubstitution, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hF ⊢
  generalize env "a" = a, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hn : n ≠ 0 := hd.elim id (K.ne_zero _ _)
  obtain ⟨hM, hN, hA⟩ := hF
  have hM0 := hM.self_of_nhds; have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds
  have ht := K.ne_zero _ _ hM0
  have hu := K.ne_zero _ _ hA0
  have ha : a ≠ 0 := left_ne_zero_of_mul hu
  have hx : P.pow t n ≠ 0 := right_ne_zero_of_mul hu
  have hka : P.powDefined a ((m + 1) * n⁻¹ + -1) := by
    rw [hk, show (k : 𝕜) + -1 = ((k - 1 : ℤ) : 𝕜) by push_cast; ring]
    exact K.int_defined a _ ha
  have hkv : P.pow a ((m + 1) * n⁻¹ + -1) = a ^ (k - 1) := by
    rw [hk, show (k : 𝕜) + -1 = ((k - 1 : ℤ) : 𝕜) by push_cast; ring, K.pow_int]
  have hshift : (m + 1) * n⁻¹ + p + -1 = p + ((k - 1 : ℤ) : 𝕜) := by
    rw [hk]; push_cast; ring
  have hcont : Tendsto (fun u : 𝕜 => a * u) (𝓝 (P.pow t n)) (𝓝 (a * P.pow t n)) :=
    (continuous_const.mul continuous_id).tendsto _
  refine ⟨⟨hN, Or.inl hn, ?_⟩, fun Φ hΦ =>
    ⟨⟨⟨Or.inl hn, hka⟩, Or.inl ⟨hn, hkv ▸ zpow_ne_zero _ ha⟩⟩, ?_⟩⟩
  · rw [hshift]
    exact hcont.eventually (K.defined_nhds _ _ (K.shift_defined _ _ _ hA0))
  convert (hΦ.comp t (K.hasDerivAt_pow_div hN0)).const_mul
    ((n * P.pow a ((m + 1) * n⁻¹ + -1))⁻¹) using 1
  · rfl
  have hm : P.pow t m * t = P.pow t n ^ k := by
    rw [← L.pow_mul_int t n k hN0, ← K.pow_add_one m ht, ← hk]
    congr 1; field_simp
  rw [hkv, hshift, K.pow_add_int _ _ _ hu, mul_zpow, zpow_sub_one₀ hx, ← hm]
  have hak := zpow_ne_zero (k - 1) ha
  field_simp

theorem rubi01_01_01_01Rule027TwoXPowersSubstitution_holds_real : rubi01_01_01_01Rule027TwoXPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule027TwoXPowersSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_01_01.PowerLaws.real

theorem rubi01_01_01_01Rule027TwoXPowersSubstitution_holds_complex : rubi01_01_01_01Rule027TwoXPowersSubstitution.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule027TwoXPowersSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_01_01.PowerLaws.complex

/-- A power of `x` is absorbed by the power of `a x ^ n` when `m / n` is an integer. -/
theorem rubi01_01_01_01Rule028TwoXPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (L : Toolkit.PowerLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule028TwoXPowersRewriting.conditions rubi01_01_01_01Rule028TwoXPowersRewriting.body rubi01_01_01_01Rule028TwoXPowersRewriting.result
      rubi01_01_01_01Rule028TwoXPowersRewriting.integrals := by
  intro env hcs t hF
  have hc := hcs (.int (.app2 .mul (.var "m") (.pow (.var "n") (.int (-1)))))
    (by simp [rubi01_01_01_01Rule028TwoXPowersRewriting])
  obtain ⟨hd, k, hk⟩ := hc
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [DefinedWithPowers, evalWithPowers] at hd hk
  simp [rubi01_01_01_01Rule028TwoXPowersRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hn : n ≠ 0 := hd.elim id (K.ne_zero _ _)
  obtain ⟨hM, hN, hA⟩ := hF
  have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds
  have hu := K.ne_zero _ _ hA0
  have ha : a ≠ 0 := left_ne_zero_of_mul hu
  have hak := zpow_ne_zero k ha
  rw [hk]
  refine ⟨⟨hN, Or.inl hn, hA.mono fun v hv => K.shift_defined _ _ k hv⟩, fun Φ hΦ =>
    ⟨⟨⟨Or.inl hn, K.int_defined a k ha⟩, Or.inl (by rw [K.pow_int]; exact hak)⟩, ?_⟩⟩
  convert hΦ.const_mul ((P.pow a k)⁻¹) using 1
  have hm : P.pow t m = P.pow t n ^ k := by
    rw [← L.pow_mul_int t n k hN0, ← hk]
    congr 1; field_simp
  rw [K.pow_int, K.pow_add_int _ _ _ hu, mul_zpow, hm]
  field_simp

theorem rubi01_01_01_01Rule028TwoXPowersRewriting_holds_real : rubi01_01_01_01Rule028TwoXPowersRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule028TwoXPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_01_01.PowerLaws.real

theorem rubi01_01_01_01Rule028TwoXPowersRewriting_holds_complex : rubi01_01_01_01Rule028TwoXPowersRewriting.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule028TwoXPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_01_01.PowerLaws.complex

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

theorem rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_01_01.PowerLaws.complex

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

theorem rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_01_01.PowerLaws.complex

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

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_01_01.PowerLaws.complex

/-- Rubi 4.17.3.0 1.1.1.1 #14 with `a ≠ 0`. -/
def rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant : CalculusRule :=
  { rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate with
    id := "integration.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant"
    conditions := rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate.conditions ++ [.ne (.var "a") (.int 0)] }

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_real_integer_exponents : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.Holds .real := fun env hcs =>
  rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents env fun c hc => hcs c (List.mem_append_left _ hc)

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_complex_integer_exponents : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.Holds .complex := fun env hcs =>
  rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents env fun c hc => hcs c (List.mem_append_left _ hc)

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (L : Toolkit.PowerLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.conditions rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.body
      rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.result rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.integrals := by
  intro env hcs t hF
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "m"))
    (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hk
  simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "mm" = mm,
    env "n" = n, env "n2" = n2, env "p" = p, env "u" = u, env "v" = w at *
  subst hk
  obtain ⟨rfl, hq, -, -, hmm, -, ha⟩ := hcs
  obtain rfl : mm = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination hmm
  simp only [K.pow_two] at hq
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, hE⟩ := hF
  have key : ∀ᶠ x in 𝓝 t, c ≠ 0 ∧ a + -(b * P.pow x n) ≠ 0 ∧
      P.pow (a + b * P.pow x n) ((-k : ℤ) : 𝕜) * P.pow (c + d * P.pow x (2 * n)) k =
        P.pow c k * (P.pow a (2 * k))⁻¹ * P.pow (a + -(b * P.pow x n)) k := by
    filter_upwards [hN, hA, hC] with x h1 h2 h3
    have hsq : P.pow x (2 * n) = P.pow x n ^ 2 := by
      have := L.pow_mul_int x n 2 h1
      rw [mul_comm]; exact_mod_cast this
    have h2' := K.ne_zero _ _ h2
    have h3' := K.ne_zero _ _ h3
    rw [hsq] at h3' ⊢
    rw [K.pow_int, K.pow_int, K.pow_int, K.pow_int,
      show (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) by push_cast; ring, K.pow_int]
    exact Toolkit.zpow_neg_mul_quadratic_zpow_of_conjugate k ha hq h2' h3'
  have h2k : P.powDefined a (2 * (k : 𝕜)) := by
    have := K.int_defined a (2 * k) ha
    rwa [Int.cast_mul, Int.cast_ofNat] at this
  have hc := key.self_of_nhds.1
  simp only [K.pow_neg_one]
  have hres : ∀ᶠ x in 𝓝 t, w * P.pow c k * (P.pow a (2 * k))⁻¹ *
      P.pow (a + -(b * P.pow x n)) k =
        w * P.pow (a + b * P.pow x n) ((-k : ℤ) : 𝕜) * P.pow (c + d * P.pow x (2 * n)) k :=
    key.mono fun x h => by linear_combination (-w) * h.2.2
  refine ⟨⟨⟨⟨K.int_defined c k hc, h2k, Or.inl (L.pow_ne _ _ h2k)⟩, hN,
    key.mono fun x h => K.int_defined _ k h.2.1⟩, ?_⟩, fun Φ hΦ => ?_⟩
  · filter_upwards [hE, hres] with x h h'
    rwa [h']
  · rwa [hres.self_of_nhds] at hΦ

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_real : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_01_01.PowerLaws.real

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_complex : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant.HoldsForAllExponents .complex :=
  rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Section01_01_01_01.PowerLaws.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_01_01Rule024LinearPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_01_01Rule024LinearPowerSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_01_01_01Rule024LinearPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_01_01Rule024LinearPowerSubstitution .complex :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h1 := h (.int (.var "m")) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h2 := h (.eq (.app2 .add (.var "m") (.var "mm")) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_holds_complex : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h1 := h (.int (.var "m")) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h2 := h (.eq (.app2 .add (.var "m") (.var "mm")) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_complex

theorem OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_holds_real : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h1 := h (.int (.var "m")) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h2 := h (.eq (.app2 .add (.var "m") (.var "mm")) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNonzeroConstant_holds_real

theorem OSR.Rubi.rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d"))) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h1 := h (.int (.var "m")) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h2 := h (.eq (.app2 .add (.var "m") (.var "mm")) (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_01Rule023LinearPowerClosedForm_holds_complex_integer_exponents : rubi01_01_01_01Rule023LinearPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_01Rule023LinearPowerClosedForm, rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_01Rule023LinearPowerClosedForm_holds_complex : rubi01_01_01_01Rule023LinearPowerClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_01Rule023LinearPowerClosedForm, rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_01Rule023LinearPowerClosedForm_holds_real : rubi01_01_01_01Rule023LinearPowerClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_01Rule023LinearPowerClosedForm, rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_01Rule023LinearPowerClosedForm_holds_real_integer_exponents : rubi01_01_01_01Rule023LinearPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_01Rule023LinearPowerClosedForm, rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_real_integer_exponents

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

theorem OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_holds_complex : rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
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
    rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting_holds_real : rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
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
    rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingNondegenerate_holds_real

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
