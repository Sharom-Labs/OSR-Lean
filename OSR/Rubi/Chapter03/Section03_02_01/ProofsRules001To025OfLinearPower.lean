module

public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Rubi.Chapter03.Section03_02.Lemmas
public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules001To025
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "g") (.pow (.var "d") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "A", "B", "n", "m", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g"))) (.int 0),
    .or (.gt (.var "p") (.int 0)) (.gt (.int (-1)) (.var "m")),
    .ne (.var "d") (.int 0)]
  priority := 19643
  description := "RUBI 3.2.1 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:17" "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#17"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
set_option maxHeartbeats 900000
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.body (rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.integrals[0]!).2 (rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[0]! ∈ rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g0
  have g3 := hc _ (show rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[3]! ∈ rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g3
  have g5 := hc _ (show rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[5]! ∈ rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g5
  rcases hm : intValue? (env "m") with _ | km
  · have H := hF.self_of_nhds
    rnorm [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,hm] at H
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | kn
  · have H := hF.self_of_nhds
    rnorm [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,hn] at H
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | kp
  · have H := hF.self_of_nhds
    rnorm [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,hp] at H
  have ep := (intValue?_eq_some_iff _ _).mp hp
  have iK : intValue? (env "m"+1)=some (km+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have iH : intValue? (env "m"+2)=some (km+2) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have ht := hF.self_of_nhds
  rnorm [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,hm,hn,hp,im,i2,iK,iH] at ht hF ⊢
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let F (x : ℝ) := env "f"+env "g"*x
  let D (x : ℝ) := c+d*x
  let U (x : ℝ) := (a+b*x)*(D x)⁻¹
  let H (u : ℝ) := b-d*u
  let N := b*c-a*d
  let J := env "g"*d⁻¹
  let L (u : ℝ) := env "A"+env "B"*Real.log (env "e"*u^kn)
  change N≠0 at g0
  change d≠0 at g5
  have dn : D t≠0 := by dsimp [D,c,d]; tauto
  obtain ⟨hN,hu,der,_⟩ := moebius_hasDerivAt_and_tendsto_inverse a b c d t dn g0
  change H (U t)*D t=N at hN
  change H (U t)≠0 at hu
  have nearH : ∀ᶠ u in 𝓝 (U t), H u≠0 := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  have nearD : ∀ᶠ w in 𝓝 t, D w≠0 := (show Continuous D by dsimp [D]; fun_prop).continuousAt.eventually_ne dn
  have idF : F t=J*D t := by dsimp only [F,J,D]; field_simp [g5]; dsimp only [c,d]; linear_combination g3
  have gm (neg : km<0) : env "g"≠0 := by
    intro zero
    have z : F t≠0 := by dsimp [F]; tauto
    exact z (by rw [idF]; simp [J,zero])
  have logp : 0<env "e"*(U t)^kn := by dsimp [U,a,b,D,c,d]; tauto
  have lognz : kp<0 → L (U t)≠0 := by dsimp [L,U,a,b,D,c,d]; tauto
  have nonU (h : kn<0) : U t≠0 := by intro z; simp [z, zero_zpow _ (show kn≠0 by omega)] at logp
  have nearU : kn<0 → ∀ᶠ u in 𝓝 (U t),u≠0 := fun h => continuousAt_id.eventually_ne (nonU h)
  have cp : ContinuousAt (fun u : ℝ => u^kn) (U t) :=
    continuousAt_zpow₀ _ _ (or_iff_not_imp_left.2 (fun h => by by_contra! q; exact h (nonU q)))
  have ca : ContinuousAt (fun u : ℝ => env "e"*u^kn) (U t) := continuousAt_const.mul cp
  have nearLog := ca.tendsto.eventually (lt_mem_nhds logp)
  have cl : ContinuousAt L (U t) := continuousAt_const.add (continuousAt_const.mul (ca.log logp.ne'))
  have nearL : kp<0 → ∀ᶠ u in 𝓝 (U t), L u≠0 := fun h => cl.eventually_ne (lognz h)
  refine ⟨⟨fun _ => g0,g5,fun neg => ⟨gm neg,g5⟩⟩,nearD,
    ⟨⟨⟨nearU,nearLog⟩,nearL⟩,fun _ => nearH,nearH.mono (fun _ nz => zpow_ne_zero _ nz)⟩,_,der,?_⟩
  change F t^km*(L (U t))^kp = N^(km+1)*J^km*((L (U t))^kp*((H (U t))^(km+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [idF,←hN]
  simp only [mul_zpow,zpow_add₀ hu,zpow_add₀ dn,zpow_ofNat]
  field_simp [hu,dn,zpow_ne_zero km hu]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "g") (.pow (.var "d") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "A", "B", "n", "m", "mn", "p"]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g"))) (.int 0),
    .or (.gt (.var "p") (.int 0)) (.gt (.int (-1)) (.var "m")),
    .ne (.var "d") (.int 0)]
  priority := 19389
  description := "RUBI 3.2.1 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:18" "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#18"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
set_option maxHeartbeats 900000
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.body (rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.integrals[0]!).2 (rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g3 := hc _ (show rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[3]! ∈ rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g3
  have g6 := hc _ (show rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[6]! ∈ rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g6
  have g8 := hc _ (show rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[8]! ∈ rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g8
  have g0 := hc _ (show rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[0]! ∈ rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g0
  have g2 := hc _ (show rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[2]! ∈ rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g2
  rcases hm : intValue? (env "m") with _ | km
  · have H := hF.self_of_nhds
    rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,hm] at H
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | kn
  · have H := hF.self_of_nhds
    rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,hn] at H
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | kp
  · have H := hF.self_of_nhds
    rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,hp] at H
  have ep := (intValue?_eq_some_iff _ _).mp hp
  have iK : intValue? (env "m"+1)=some (km+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have iH : intValue? (env "m"+2)=some (km+2) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have emn : env "mn"=-(kn:ℝ) := by linarith only [en,g0]
  have hmn : intValue? (env "mn")=some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [emn]; push_cast; rfl)
  have kpos : 0 < kn := by rw [en] at g2; exact_mod_cast g2
  have ht := hF.self_of_nhds
  rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,hm,hn,hp,im,i2,iK,iH,hmn] at ht hF ⊢
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let F (x : ℝ) := env "f"+env "g"*x
  let D (x : ℝ) := c+d*x
  let U (x : ℝ) := (a+b*x)*(D x)⁻¹
  let H (u : ℝ) := b-d*u
  let N := b*c-a*d
  let J := env "g"*d⁻¹
  let L (u : ℝ) := env "A"+env "B"*Real.log (env "e"*u^kn)
  change N≠0 at g3
  change d≠0 at g8
  have dn : D t≠0 := ht.2.1.1.2 kpos
  obtain ⟨hN,hu,der,_⟩ := moebius_hasDerivAt_and_tendsto_inverse a b c d t dn g3
  change H (U t)*D t=N at hN
  change H (U t)≠0 at hu
  have nearH : ∀ᶠ u in 𝓝 (U t), H u≠0 := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  have nearD : ∀ᶠ w in 𝓝 t, D w≠0 := (show Continuous D by dsimp [D]; fun_prop).continuousAt.eventually_ne dn
  have idF : F t=J*D t := by dsimp only [F,J,D]; field_simp [g8]; dsimp only [c,d]; linear_combination g6
  have gm (neg : km<0) : env "g"≠0 := by
    intro zero
    have z : F t≠0 := by dsimp [F]; tauto
    exact z (by rw [idF]; simp [J,zero])
  have arg : env "e"*(a+b*t)^kn*(D t)^(-kn) = env "e"*(U t)^kn := by dsimp [U]; rw [mul_zpow,inv_zpow,zpow_neg]; ring
  have logp : 0<env "e"*(U t)^kn := by rw [←arg,zpow_neg]; exact ht.2.1.2
  have lognz : kp<0 → L (U t)≠0 := by dsimp [L]; rw [←arg,zpow_neg]; exact ht.2.2
  have nonU (h : kn<0) : U t≠0 := by intro z; simp [z, zero_zpow _ (show kn≠0 by omega)] at logp
  have nearU : kn<0 → ∀ᶠ u in 𝓝 (U t),u≠0 := fun h => continuousAt_id.eventually_ne (nonU h)
  have cp : ContinuousAt (fun u : ℝ => u^kn) (U t) :=
    continuousAt_zpow₀ _ _ (or_iff_not_imp_left.2 (fun h => by by_contra! q; exact h (nonU q)))
  have ca : ContinuousAt (fun u : ℝ => env "e"*u^kn) (U t) := continuousAt_const.mul cp
  have nearLog := ca.tendsto.eventually (lt_mem_nhds logp)
  have cl : ContinuousAt L (U t) := continuousAt_const.add (continuousAt_const.mul (ca.log logp.ne'))
  have nearL : kp<0 → ∀ᶠ u in 𝓝 (U t), L u≠0 := fun h => cl.eventually_ne (lognz h)
  refine ⟨⟨fun _ => g3,g8,fun neg => ⟨gm neg,g8⟩⟩,nearD,
    ⟨⟨⟨nearU,nearLog⟩,nearL⟩,fun _ => nearH,nearH.mono (fun _ nz => zpow_ne_zero _ nz)⟩,_,der,?_⟩
  have conv : env "e"*(a+b*t)^kn*((D t)^kn)⁻¹=env "e"*(U t)^kn := by simpa only [zpow_neg] using arg
  rw [show env "e"*(env "a"+env "b"*t)^kn*((env "c"+env "d"*t)^kn)⁻¹ = _ from conv]
  change F t^km*(L (U t))^kp = N^(km+1)*J^km*((L (U t))^kp*((H (U t))^(km+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [idF,←hN]
  simp only [mul_zpow,zpow_add₀ hu,zpow_add₀ dn,zpow_ofNat]
  field_simp [hu,dn,zpow_ne_zero km hu]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "g") (.pow (.var "b") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "A", "B", "n", "m", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0),
    .or (.gt (.var "p") (.int 0)) (.gt (.int (-1)) (.var "m")),
    .ne (.var "b") (.int 0)]
  priority := 19067
  description := "RUBI 3.2.1 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:15" "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#15"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
set_option maxHeartbeats 900000
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.body (rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.integrals[0]!).2 (rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[0]! ∈ rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  have g3 := hc _ (show rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[3]! ∈ rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  have g5 := hc _ (show rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[5]! ∈ rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g0 g3 g5
  rcases hm : intValue? (env "m") with _ | km
  · have H := hF.self_of_nhds; rnorm [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,hm] at H
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | kn
  · have H := hF.self_of_nhds; rnorm [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,hn] at H
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | kp
  · have H := hF.self_of_nhds; rnorm [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,hp] at H
  have ep := (intValue?_eq_some_iff _ _).mp hp
  have iK : intValue? (env "m"+1)=some (km+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have iH : intValue? (env "m"+2)=some (km+2) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have ht := hF.self_of_nhds
  rnorm [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,hm,hn,hp,im,i2,iK,iH] at ht hF ⊢
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let F (x : ℝ) := env "f"+env "g"*x
  let A (x : ℝ) := a+b*x
  let D (x : ℝ) := c+d*x
  let U (x : ℝ) := (A x)*(D x)⁻¹
  let H (u : ℝ) := b-d*u
  let N := b*c-a*d
  let J := env "g"*b⁻¹
  let L (u : ℝ) := env "A"+env "B"*Real.log (env "e"*u^kn)
  change N≠0 at g0
  change b≠0 at g5
  have dn : D t≠0 := by dsimp [D,c,d]; tauto
  obtain ⟨hN,hu,der,_⟩ := moebius_hasDerivAt_and_tendsto_inverse a b c d t dn g0
  change H (U t)*D t=N at hN
  change H (U t)≠0 at hu
  have nearH : ∀ᶠ u in 𝓝 (U t), H u≠0 := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  have nearD : ∀ᶠ w in 𝓝 t, D w≠0 := (show Continuous D by dsimp [D]; fun_prop).continuousAt.eventually_ne dn
  have idF : F t=J*A t := by dsimp only [F,J,A]; field_simp [g5]; linear_combination g3
  have idA : A t=U t*D t := by dsimp [A,U]; field_simp [dn]
  have gm (neg : km<0) : env "g"≠0 := by
    intro zero; have z : F t≠0 := by dsimp [F]; tauto
    exact z (by rw [idF]; simp [J,zero])
  have logp : 0<env "e"*(U t)^kn := by dsimp [U,A,D,a,b,c,d]; tauto
  have lognz : kp<0 → L (U t)≠0 := by dsimp [L,U,A,D,a,b,c,d]; tauto
  have nonU (h : kn<0) : U t≠0 := by intro z; simp [z, zero_zpow _ (show kn≠0 by omega)] at logp
  have nearU : kn<0 → ∀ᶠ u in 𝓝 (U t),u≠0 := fun h => continuousAt_id.eventually_ne (nonU h)
  have cp : ContinuousAt (fun u : ℝ => u^kn) (U t) := continuousAt_zpow₀ _ _ (or_iff_not_imp_left.2 (fun h => by by_contra! q; exact h (nonU q)))
  have ca : ContinuousAt (fun u : ℝ => env "e"*u^kn) (U t) := continuousAt_const.mul cp
  have nearLog := ca.tendsto.eventually (lt_mem_nhds logp)
  have cl : ContinuousAt L (U t) := continuousAt_const.add (continuousAt_const.mul (ca.log logp.ne'))
  have nearL : kp<0 → ∀ᶠ u in 𝓝 (U t),L u≠0 := fun h => cl.eventually_ne (lognz h)
  have nearM (neg : km<0) : ∀ᶠ u in 𝓝 (U t),u≠0 := by
    apply continuousAt_id.eventually_ne
    intro hz
    change U t = 0 at hz
    have nz : F t≠0 := ht.1 neg
    exact nz (by rw [idF,idA,hz]; simp)
  refine ⟨⟨fun _ => g0,g5,fun neg => ⟨gm neg,g5⟩⟩,nearD,
    ⟨⟨nearM,⟨⟨nearU,nearLog⟩,nearL⟩⟩,fun _ => nearH,
      nearH.mono (fun _ nz => zpow_ne_zero _ nz)⟩,_,der,?_⟩
  change F t^km*(L (U t))^kp = N^(km+1)*J^km*((U t)^km*(L (U t))^kp*((H (U t))^(km+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [idF,idA,←hN]
  simp only [mul_zpow,zpow_add₀ hu,zpow_add₀ dn,zpow_ofNat]
  field_simp [hu,dn,zpow_ne_zero km hu]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "g") (.pow (.var "b") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "A", "B", "n", "m", "mn", "p"]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0),
    .or (.gt (.var "p") (.int 0)) (.gt (.int (-1)) (.var "m")),
    .ne (.var "b") (.int 0)]
  priority := 19001
  description := "RUBI 3.2.1 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:16" "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#16"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
set_option maxHeartbeats 900000
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.body (rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.integrals[0]!).2 (rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g3 := hc _ (show rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[3]! ∈ rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g3
  have g6 := hc _ (show rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[6]! ∈ rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g6
  have g8 := hc _ (show rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[8]! ∈ rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g8
  have g0 := hc _ (show rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[0]! ∈ rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g0
  have g2 := hc _ (show rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[2]! ∈ rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g2
  rcases hm : intValue? (env "m") with _ | km
  · have H := hF.self_of_nhds
    rnorm [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,hm] at H
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | kn
  · have H := hF.self_of_nhds
    rnorm [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,hn] at H
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | kp
  · have H := hF.self_of_nhds
    rnorm [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,hp] at H
  have ep := (intValue?_eq_some_iff _ _).mp hp
  have iK : intValue? (env "m"+1)=some (km+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have iH : intValue? (env "m"+2)=some (km+2) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have emn : env "mn"=-(kn:ℝ) := by linarith only [en,g0]
  have hmn : intValue? (env "mn")=some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [emn]; push_cast; rfl)
  have kpos : 0 < kn := by rw [en] at g2; exact_mod_cast g2
  have ht := hF.self_of_nhds
  rnorm [rubi03_02_01Rule017LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,hm,hn,hp,im,i2,iK,iH,hmn] at ht hF ⊢
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let F (x : ℝ) := env "f"+env "g"*x
  let A (x : ℝ) := a+b*x
  let D (x : ℝ) := c+d*x
  let U (x : ℝ) := (A x)*(D x)⁻¹
  let H (u : ℝ) := b-d*u
  let N := b*c-a*d
  let J := env "g"*b⁻¹
  let L (u : ℝ) := env "A"+env "B"*Real.log (env "e"*u^kn)
  change N≠0 at g3
  change b≠0 at g8
  have dn : D t≠0 := ht.2.1.1.2 kpos
  obtain ⟨hN,hu,der,_⟩ := moebius_hasDerivAt_and_tendsto_inverse a b c d t dn g3
  change H (U t)*D t=N at hN
  change H (U t)≠0 at hu
  have nearH : ∀ᶠ u in 𝓝 (U t), H u≠0 := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  have nearD : ∀ᶠ w in 𝓝 t, D w≠0 := (show Continuous D by dsimp [D]; fun_prop).continuousAt.eventually_ne dn
  have idF : F t=J*A t := by dsimp only [F,J,A]; field_simp [g8]; linear_combination g6
  have idA : A t=U t*D t := by dsimp [A,U]; field_simp [dn]
  have gm (neg : km<0) : env "g"≠0 := by
    intro zero; have z : F t≠0 := by dsimp [F]; tauto
    exact z (by rw [idF]; simp [J,zero])
  have arg : env "e"*(a+b*t)^kn*(D t)^(-kn) = env "e"*(U t)^kn := by dsimp [U]; rw [mul_zpow,inv_zpow,zpow_neg]; ring
  have logp : 0<env "e"*(U t)^kn := by rw [←arg,zpow_neg]; exact ht.2.1.2
  have lognz : kp<0 → L (U t)≠0 := by dsimp [L]; rw [←arg,zpow_neg]; exact ht.2.2
  have nonU (h : kn<0) : U t≠0 := by intro z; simp [z, zero_zpow _ (show kn≠0 by omega)] at logp
  have nearU : kn<0 → ∀ᶠ u in 𝓝 (U t),u≠0 := fun h => continuousAt_id.eventually_ne (nonU h)
  have cp : ContinuousAt (fun u : ℝ => u^kn) (U t) :=
    continuousAt_zpow₀ _ _ (or_iff_not_imp_left.2 (fun h => by by_contra! q; exact h (nonU q)))
  have ca : ContinuousAt (fun u : ℝ => env "e"*u^kn) (U t) := continuousAt_const.mul cp
  have nearLog := ca.tendsto.eventually (lt_mem_nhds logp)
  have cl : ContinuousAt L (U t) := continuousAt_const.add (continuousAt_const.mul (ca.log logp.ne'))
  have nearL : kp<0 → ∀ᶠ u in 𝓝 (U t), L u≠0 := fun h => cl.eventually_ne (lognz h)
  have nearM (neg : km<0) : ∀ᶠ u in 𝓝 (U t),u≠0 := by
    apply continuousAt_id.eventually_ne
    intro hz
    change U t = 0 at hz
    have nz : F t≠0 := ht.1 neg
    exact nz (by rw [idF,idA,hz]; simp)
  refine ⟨⟨fun _ => g3,g8,fun neg => ⟨gm neg,g8⟩⟩,nearD,
    ⟨⟨nearM,⟨⟨nearU,nearLog⟩,nearL⟩⟩,fun _ => nearH,
      nearH.mono (fun _ nz => zpow_ne_zero _ nz)⟩,_,der,?_⟩
  have conv : env "e"*(a+b*t)^kn*((D t)^kn)⁻¹=env "e"*(U t)^kn := by simpa only [zpow_neg] using arg
  rw [show env "e"*(env "a"+env "b"*t)^kn*((env "c"+env "d"*t)^kn)⁻¹ = _ from conv]
  change F t^km*(L (U t))^kp = N^(km+1)*J^km*((U t)^km*(L (U t))^kp*((H (U t))^(km+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [idF,idA,←hN]
  simp only [mul_zpow,zpow_add₀ hu,zpow_add₀ dn,zpow_ofNat]
  field_simp [hu,dn,zpow_ne_zero km hu]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.sampleAssignment (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="e" ∨ s="g" ∨ s="n" ∨ s="B" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (f + g x)^m (A + B log(e ((a + b x)/(c + d x))^n)), when g (m + 1) ≠ 0 and n ≠ 0 -/
def rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n"))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .ne (.var "m") (.int (-1)), .ne (.var "m") (.int (-2)),
    .ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9152
  description := "∫ (f + g x)^m (A + B log(e ((a + b x)/(c + d x))^n)), when g (m + 1) ≠ 0 and n ≠ 0"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:13" "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#13"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.sampleAssignment := by
    norm_num [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.sampleAssignment "x" w) rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate rfl rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate] at hi
    subst i
    rfl

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_add_one _root_.OSR.Toolkit.intValue_complex_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

def Section03_02_01.conditionUpperBIsZero : Condition := .eq (.var "B") (.int 0)

def rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase : CalculusRule := { rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate with
  id := rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.id ++ "ConstantLogCase"
  conditions := rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.conditions ++ [Section03_02_01.conditionUpperBIsZero] }

theorem rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase.conditions rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.body rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.result rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.integrals
  intro env guards t source
  have hc (g : Condition) (hg : g ∈ rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.conditions) := guards g (List.mem_append_left _ hg)
  have extra := guards Section03_02_01.conditionUpperBIsZero (by simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase])
  simp [Section03_02_01.conditionUpperBIsZero,Condition.Holds,Defined,eval,FieldInterpretation.complex] at extra
  change ∀ᶠ z in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" z) rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.body at source
  have hF := source

  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by normalise [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN0
  have hN1 := hc (.ne (.var "n") (.int 0)) (by normalise [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN1
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_m] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (i : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hi0 : i ≠ 0 := by intro h; apply hN1; rw [h_n, h]; simp
  have hBne : ∀ w, env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ i ≠ 0 → (env "a" + env "b" * w) ≠ 0 := by
    intro w h h0
    rw [h0, zero_mul, zero_zpow i hi0, mul_zero] at h
    exact h rfl
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.body →
      (k < 0 → ¬(env "f" + env "g" * w) = 0) ∧ ¬(env "c" + env "d" * w) = 0 ∧ env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ i ≠ 0 := by
    intro w h
    normalise [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hm1] at h
    exact ⟨h.1,h.2.1.1,mul_ne_zero h.2.2.1 h.2.2.2⟩
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    normalise [Defined, eval, FieldInterpretation.complex, hk_m, e1, hm1]
    exact ⟨fun h => h1 (by omega), hBne w h3, h2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    normalise [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithIntegralValues, hk_n, e1, hm1, hN0]
    exact ⟨fun h => h1 (by omega), ⟨h2', fun _ => ⟨hBne w h3, h2'⟩⟩, mul_ne_zero_iff.mp h3⟩
  · simp only [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hF0, hC0, hpos⟩ := hD t hF.self_of_nhds
    have hFk : (env "f" + env "g" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hF0 h)
      · exact Or.inr (by omega)
    have hK : (k:ℂ)+1≠0 := by simpa [h_m] using hN0.2
    have hp := Section03.hasDerivAt_linear_power_primitive (env "f") (env "g") (env "A") t k hFk hN0.1 hK
    simpa [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate,eval,FieldInterpretation.complex,assignmentWithIntegralValues,e1,hk_m,hk_n,hm1,extra,h_m] using hp

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.conditions rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.body rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.result rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN0
  have hN1 := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN1
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hi0 : i ≠ 0 := by intro h; apply hN1; rw [h_n, h]; simp
  have hBne : ∀ w, 0 < env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ i → (env "a" + env "b" * w) ≠ 0 := by
    intro w h h0
    rw [h0, zero_mul, zero_zpow i hi0, mul_zero] at h
    exact lt_irrefl 0 h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.body →
      (k < 0 → ¬(env "f" + env "g" * w) = 0) ∧ ¬(env "c" + env "d" * w) = 0 ∧ 0 < env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ i := by
    intro w h
    simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hm1] at h
    first | exact ⟨h.1, h.2.1.1, h.2.2⟩ | exact ⟨h.1, h.2.1, h.2.2⟩ | tauto
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hk_m, e1, hm1]
    first | exact ⟨fun h => h1 (by omega), hBne w h3, h2'⟩ | exact ⟨fun h => h1 (by omega), mul_ne_zero (hBne w h3) h2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hD w hw
    simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_n, e1, hm1, hN0]
    exact ⟨fun h => h1 (by omega), ⟨h2', fun _ => ⟨hBne w h3, h2'⟩⟩, h3⟩
  · simp only [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hF0, hC0, hpos⟩ := hD t hF.self_of_nhds
    have hA0 := hBne t hpos
    have hFk : (env "f" + env "g" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hF0 h)
      · exact Or.inr (by omega)
    have hFk1 : (env "f" + env "g" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hFk with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.result) =
        fun w => (env "f" + env "g" * w) ^ (k + 1) * (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ i)) * (env "g" * (env "m" + 1))⁻¹ +
          -1 * env "B" * env "n" * (env "b" * env "c" + -1 * env "a" * env "d") * (env "g" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_n, e1, hm1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hFd : HasDerivAt (fun w => (env "f" + env "g" * w)) (env "g") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
    have hAd : HasDerivAt (fun w => (env "a" + env "b" * w)) (env "b") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
    have hCd : HasDerivAt (fun w => (env "c" + env "d" * w)) (env "d") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
    have hQ := hAd.mul (hCd.inv hC0)
    have hFp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hFk1) hFd
    have hL := (Toolkit.hasDerivAt_log_monomial (env "e") ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) i hpos).comp t hQ
    have hΛ := (hL.const_mul (env "B")).const_add (env "A")
    refine (((hFp.mul hΛ).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    simp [rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n, e1, hm1]
    rw [Toolkit.real_zpow_succ_of _ _ hFk]
    simp only [h_m, h_n] at *
    try casesm* _ ∧ _
    field_simp
    ring

end

section
open OSR OSR.Calculus

/-- integration.rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase.conditions rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase.body rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase.result rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerateConstantLogCase.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.conditions rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.body rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.result rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate.integrals from rubi03_02_01Rule014LinearPowerTimesLinearInLogOfPowerOfQuotientOfLinearByLinearReductionListCopyNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction with NeQ[b, 0] (numerically checked) -/
def rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "n")) (.var "p")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9043
  description := "rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReduction with NeQ[b, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:1" "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.2.1 #1** with `b c - a d ≠ 0`, `b ≠ 0` and `p > 0`, over ℝ: `d/dx log (e ((a + b x)/(c + d x))ⁿ) = n (b c - a d) / ((a + b x)(c + d x))`. -/
theorem rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate_holds_real_integer_exponents : rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.conditions rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.body
    rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.result rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate])
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hm1] at h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkp, hm1] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have h_p : env "p" = (q : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hq : 0 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : FieldInterpretation.real.lt ((((0 : ℤ)) : ℚ) : ℝ) ((q : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have e1 : intValue? (env "p" + -1 * 1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have e1' : intValue? (env "p" + -1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.body →
      ¬env "c" + env "d" * w = 0 ∧ 0 < env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ j := by
    intro w h
    simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkp, hm1, hq0] at h
    first | exact h | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1, h.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw' := hw
    simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkp, hm1, hq0] at hw'
    simp [Defined, eval, FieldInterpretation.real, hkn, e1, e1', hm1, hq1]
    exact ⟨hw', (hD w hw).1⟩
  · filter_upwards [hF] with w hw
    have hw' := hw
    simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkp, hm1, hq0] at hw'
    simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hkp, hm1, hq0, hb0]
    first | exact hw' | exact ⟨hw', hb0⟩
  · simp only [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hc0, hpos⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) ^ j)) ^ (q - 1) * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, e1, e1', hm1]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.body = (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) ^ j)) ^ q := by
      simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, eval, FieldInterpretation.real, hkn, hkp, hm1]
    set bi := (env "b")⁻¹ with hbi_def
    have hbb : env "b" * bi = 1 := by rw [hbi_def]; exact mul_inv_cancel₀ hb0
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.result) =
        fun w => (env "a" + env "b" * w) * (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) ^ j)) ^ q * bi +
          -1 * env "B" * env "n" * env "p" * (env "b" * env "c" + -1 * env "a" * env "d") * bi * Φ "I1" w := by
      funext w
      simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hkp, hm1, hbi_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hCd : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
    have hAd : HasDerivAt (fun w => env "a" + env "b" * w) (env "b") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
    have hQ : HasDerivAt (fun w => (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹)
        (env "b" * (env "c" + env "d" * t)⁻¹ + (env "a" + env "b" * t) * (-env "d" / (env "c" + env "d" * t) ^ 2)) t :=
      hAd.mul (hCd.inv hc0)
    have hL := (Toolkit.hasDerivAt_log_monomial (env "e") ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) j hpos).comp t hQ
    have hZ := mul_intCast_div_self_of_monomial_pos (env "e") ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) j hpos
    have hA := (hL.const_mul (env "B")).const_add (env "A")
    have hAq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hA
    refine (((hAd.mul hAq).mul_const bi).add (hΦ'.const_mul (-1 * env "B" * env "n" * env "p" * (env "b" * env "c" + -1 * env "a" * env "d") * bi))).congr_deriv ?_
    simp only [Function.comp_def]
    have hL1 : (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) ^ j)) ^ q =
        (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) ^ j)) ^ (q - 1) *
          (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) ^ j)) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have hC2 : -env "d" / (env "c" + env "d" * t) ^ 2 = -env "d" * (env "c" + env "d" * t)⁻¹ ^ 2 := by
      rw [div_eq_mul_inv, inv_pow]
    have hCC : (env "c" + env "d" * t) * (env "c" + env "d" * t)⁻¹ = 1 := mul_inv_cancel₀ hc0
    rw [hL1, hC2]
    generalize (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) ^ j)) ^ (q - 1) = L1
    generalize (env "A" + env "B" * Real.log (env "e" * ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) ^ j)) = L
    generalize (j : ℝ) / ((env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹) = Z at hZ ⊢
    generalize (env "c" + env "d" * t)⁻¹ = Ci at hZ hCC ⊢
    clear_value bi
    simp only [h_n, h_p] at hbb ⊢
    linear_combination (-env "B" * L1 * bi * (q : ℝ) * (Ci * env "a" * env "d" + Ci * env "b" * env "d" * t - env "b")) * hZ +
      (-env "B" * L1 * env "b" * bi * (j : ℝ) * (q : ℝ)) * hCC + (L * L1) * hbb

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction with NeQ[b, 0]; NeQ[n, 0] -/
def rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.int (-1))))))) (.var "p"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "n")) (.var "p")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.int (-1))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n", "mn", "p"]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .int (.var "p"), .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9161
  description := "rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReduction with NeQ[b, 0]; NeQ[n, 0]"
  provenance := Section03_02.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:2" "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#2"

/-- `d/dw log (e Aⁿ C^m) = n b/A + m d/C` for linear `A`, `C`, where the argument is
positive and `n, m ≠ 0`. -/
theorem Section03_02_01.hasDerivAt_log_mul_two_linear_powers (e a b c d : ℝ) (n m : ℤ) (t : ℝ) (hn : n ≠ 0) (hm : m ≠ 0)
    (h : 0 < e * (a + b * t) ^ n * (c + d * t) ^ m) :
    a + b * t ≠ 0 ∧ c + d * t ≠ 0 ∧
    HasDerivAt (fun w => Real.log (e * (a + b * w) ^ n * (c + d * w) ^ m))
      ((n : ℝ) * b * (a + b * t)⁻¹ + (m : ℝ) * d * (c + d * t)⁻¹) t := by
  have hA : a + b * t ≠ 0 := by
    intro h0
    rw [h0, zero_zpow n hn, mul_zero, zero_mul] at h
    exact lt_irrefl 0 h
  have hC : c + d * t ≠ 0 := by
    intro h0
    rw [h0, zero_zpow m hm, mul_zero] at h
    exact lt_irrefl 0 h
  have he : e ≠ 0 := by rintro rfl; simp at h
  refine ⟨hA, hC, ?_⟩
  have hAd : HasDerivAt (fun w => a + b * w) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have hCd : HasDerivAt (fun w => c + d * w) d t := by
    simpa using ((hasDerivAt_id' t).const_mul d).const_add c
  have hAp := (hasDerivAt_zpow n _ (Or.inl hA)).comp t hAd
  have hCp := (hasDerivAt_zpow m _ (Or.inl hC)).comp t hCd
  have hg := ((hAp.const_mul e).mul hCp).log h.ne'
  convert hg using 1
  all_goals first
    | (funext w; simp [Function.comp_def]; done)
    | (simp only [Function.comp_def, Pi.mul_apply]
       rw [zpow_sub_one₀ hA, zpow_sub_one₀ hC]
       have hAp0 := zpow_ne_zero n hA
       have hCq0 := zpow_ne_zero m hC
       generalize a + b * t = A at *
       generalize c + d * t = C at *
       field_simp
       try ring)

theorem rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents : rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.conditions rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.body rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.result rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hN_n : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hnm := hc (.eq (.app2 .add (.var "n") (.var "mn")) (.int 0)) (by simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hnm
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_n] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_mn : intValue? (env "mn") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_n, hk_mn] at h
  have h_mn : env "mn" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hk_mn
  rcases hk_p : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_n, hk_mn, hk_p] at h
  have h_p : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hg_p := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate])
  have hkpos : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_p
    rw [h_p] at hg_p
    have h' : FieldInterpretation.real.lt ((((0 : ℤ)) : ℚ) : ℝ) ((k : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_p
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hi0 : i ≠ 0 := by intro h; apply hN_n; rw [h_n, h]; simp
  have hji : j = -i := by
    have : (j : ℝ) = -(i : ℝ) := by rw [← h_mn, ← h_n]; linear_combination hnm
    exact_mod_cast this
  subst hji
  have e1 : intValue? (env "p" + -1 * 1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have e1' : intValue? (env "p" + -1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.body →
      0 < (env "e" * (env "a" + env "b" * w) ^ i * ((env "c" + env "d" * w) ^ i)⁻¹) := by
    intro w h
    simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_n, hk_mn, hk_p, hk0, -Real.log_eq_zero] at h
    first | exact h.2 | exact h.1.2
  have hAC : ∀ w, 0 < (env "e" * (env "a" + env "b" * w) ^ i * ((env "c" + env "d" * w) ^ i)⁻¹) → (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    have h' : 0 < env "e" * (env "a" + env "b" * w) ^ i * (env "c" + env "d" * w) ^ (-i) := by rwa [zpow_neg]
    obtain ⟨h1, h2, -⟩ := Section03_02_01.hasDerivAt_log_mul_two_linear_powers (env "e") (env "a") (env "b") (env "c") (env "d") i (-i) w hi0 (by omega) h'
    exact ⟨h1, h2⟩
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hpw := hD w hw
    obtain ⟨hA, hC⟩ := hAC w hpw
    simp [Defined, eval, FieldInterpretation.real, hm1, hk_n, e1, e1', hk1, hA, hC, hpw, zpow_ne_zero i hA, zpow_ne_zero i hC, -Real.log_eq_zero]
  · filter_upwards [hF] with w hw
    have hpw := hD w hw
    obtain ⟨hA, hC⟩ := hAC w hpw
    simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, hk_n, hk_p, hk0, hA, hC, hpw, hb, zpow_ne_zero i hA, zpow_ne_zero i hC, -Real.log_eq_zero]
  · simp only [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hpt := hD t hF.self_of_nhds
    obtain ⟨hA, hC⟩ := hAC t hpt
    have hpt' : 0 < env "e" * (env "a" + env "b" * t) ^ i * (env "c" + env "d" * t) ^ (-i) := by rwa [zpow_neg]
    obtain ⟨-, -, hL⟩ := Section03_02_01.hasDerivAt_log_mul_two_linear_powers (env "e") (env "a") (env "b") (env "c") (env "d") i (-i) t hi0 (by omega) hpt'
    have hfe : (fun w => Real.log (env "e" * (env "a" + env "b" * w) ^ i * (env "c" + env "d" * w) ^ (-i))) = fun w => Real.log (env "e" * (env "a" + env "b" * w) ^ i * ((env "c" + env "d" * w) ^ i)⁻¹) := by
      funext w; rw [zpow_neg]
    rw [hfe] at hL
    have hΦ' : HasDerivAt (Φ "I1") ((env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * t) ^ i * ((env "c" + env "d" * t) ^ i)⁻¹)) ^ (k - 1) * (env "c" + env "d" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hm1, hk_n, e1, e1', -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.body = (env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * t) ^ i * ((env "c" + env "d" * t) ^ i)⁻¹)) ^ k := by
      simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, eval, FieldInterpretation.real, hm1, hk_n, hk_mn, hk_p, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate.result) =
        fun w => (env "a" + env "b" * w) * (env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * w) ^ i * ((env "c" + env "d" * w) ^ i)⁻¹)) ^ k * (env "b")⁻¹ +
          -1 * env "B" * env "n" * env "p" * (env "b" * env "c" + -1 * env "a" * env "d") * (env "b")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hm1, hk_n, hk_p, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hAd : HasDerivAt (fun w => (env "a" + env "b" * w)) (env "b") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
    have hΛ := (hL.const_mul (env "B")).const_add (env "A")
    have hΛk := HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hΛ
    refine (((hAd.mul hΛk).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    have hk' : (env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * t) ^ i * ((env "c" + env "d" * t) ^ i)⁻¹)) ^ k = (env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * t) ^ i * ((env "c" + env "d" * t) ^ i)⁻¹)) ^ (k - 1) * (env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * t) ^ i * ((env "c" + env "d" * t) ^ i)⁻¹)) := by
      rw [← Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hk']
    simp only [h_n, h_p] at *
    generalize (env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * t) ^ i * ((env "c" + env "d" * t) ^ i)⁻¹)) ^ (k - 1) = Lk
    generalize (env "A" + env "B" * Real.log (env "e" * (env "a" + env "b" * t) ^ i * ((env "c" + env "d" * t) ^ i)⁻¹)) = Lm
    generalize hAe : (env "a" + env "b" * t) = A at hA ⊢
    generalize hCe : (env "c" + env "d" * t) = C at hC ⊢
    field_simp
    subst hAe hCe
    push_cast
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.2.1 #3: rewriting as the same integral. -/
theorem rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.conditions
      rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.body rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.result
      rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_real : rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .real :=
  rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_complex : rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi03_02_01Rule004PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 3.2.1 #21: rewriting as the same integral. -/
theorem rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.conditions
      rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.body rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.result
      rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_real : rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .real :=
  rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_complex : rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.2.1 #1: lowering `p` by 1. -/
theorem rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.conditions
      rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.body rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.result
      rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (A + B * I.ln (e * P.pow ((a + b * x) * (c + d * x)⁻¹) n))
    (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => A + B * I.ln (e * P.pow ((a + b * v) * (c + d * v)⁻¹) n))
    hbd.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => e * P.pow ((a + b * v) * (c + d * v)⁻¹) n)
    (lc.ln _ hbc.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => (a + b * v) * (c + d * v)⁻¹)
    hbb.self_of_nhds ((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_inv hba0))).const_mul _)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (A + B * I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) (p + (-1)) = P.pow
    (A + B * I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) p /
    (A + B * I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (A + B * I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) (p + (-1)) = W1 at *
  generalize P.pow (A + B * I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n)) p = W2 at *
  generalize I.ln (e * P.pow ((a + b * t) * (c + d * t)⁻¹) n) = ln1 at *
  generalize P.pow ((a + b * t) * (c + d * t)⁻¹) n = W3 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : (a + b * t) * (c + d * t)⁻¹ = z2 at *
  generalize hz4 : A + B * ln1 = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz4
  grind

theorem rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate_holds_real : rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi03_02_01Rule006PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_real : rubi03_02_01Rule006PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi03_02_01Rule006PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_complex : rubi03_02_01Rule006PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi03_02_01Rule024LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_real : rubi03_02_01Rule024LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi03_02_01Rule024LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_complex : rubi03_02_01Rule024LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real_integer_exponents : rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate]) (by simp)
    rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real_integer_exponents : rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate]) (by simp)
    rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting.conditions rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting.body rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting.result rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "u0" = u0, env "u1" = u1, env "n" = n,
      env "v0" = v0, env "v1" = v1, env "mn" = mn, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : mn = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := u0 + u1 * x) (e := (k1 : 𝕜)) (r := (u0 + u1
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hz1 : (v0 + v1 * x) ^ (-k1) = ((v0 + v1
      * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := v0 + v1 * x) (e := -(k1 : 𝕜)) (r := ((v0 + v1
      * x) ^ k1)⁻¹) (-k1) (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := v0 + v1 * x) (e := (k1 : 𝕜)) (r := (v0 + v1
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H9 H10 ⊢
  exact ⟨⟨⟨hp1.1, hp3.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))⟩, H9⟩, H10⟩

theorem rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_real : rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_complex : rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .complex := rubi03_02_01Rule007PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.conditions rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.body rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.result rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "A" = A, env "B" = B, env "e" = e,
      env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "d" = d, env "mn" = mn,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : mn = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (k1 : 𝕜)) (r := (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : (c + d * x) ^ (-k1) = ((c + d
      * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -(k1 : 𝕜)) (r := ((c + d
      * x) ^ k1)⁻¹) (-k1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H12))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H13 H14 ⊢
  exact ⟨H10, ⟨⟨hp1.1, hp3.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H12))⟩, H13⟩, H14⟩

theorem rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_real : rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_complex : rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .complex := rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.conditions rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.body rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.result rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "w0" = w0, env "w1" = w1, env "m" = m, env "A" = A, env "B" = B, env "e" = e,
      env "u0" = u0, env "u1" = u1, env "n" = n, env "v0" = v0, env "v1" = v1, env "mn" = mn,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : mn = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨H9, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := u0 + u1 * x) (e := (k1 : 𝕜)) (r := (u0 + u1
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : (v0 + v1 * x) ^ (-k1) = ((v0 + v1
      * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := v0 + v1 * x) (e := -(k1 : 𝕜)) (r := ((v0 + v1
      * x) ^ k1)⁻¹) (-k1) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := v0 + v1 * x) (e := (k1 : 𝕜)) (r := (v0 + v1
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H11))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H12 H13 ⊢
  exact ⟨H9, ⟨⟨hp1.1, hp3.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))⟩, H12⟩, H13⟩

theorem rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_real : rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_complex : rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .complex := rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting.conditions rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting.body rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting.result rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "d" = d, env "mn" = mn, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : mn = -n := by linear_combination hq1
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n) (r := (P.pow (c + d * x) (-n))⁻¹) (-1) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2]
  have hx1 : P.pow (c + d * x) (-n) ≠ 0 := (L.pow_ne H9)
  have ha1 : e * P.pow (a + b * x) n * (P.pow (c + d * x) (-n))⁻¹⁻¹ = e * P.pow (a + b * x) n
      * P.pow (c + d * x) (-n) := by field_simp
  simp only [ha1]
  exact ⟨⟨⟨⟨H8, hp1.1, inv_ne_zero ((L.pow_ne H9))⟩, H10⟩, H11⟩, trivial⟩

theorem rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_real : rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_complex : rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .complex := rubi03_02_01Rule005PowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction.conditions rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction.body rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction.result rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "A" = A, env "B" = B, env "e" = e,
      env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "d" = d, env "mn" = mn at *
  obtain ⟨hq1, H1, H2, -, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : mn = -n := by linear_combination hq1
  obtain ⟨H11, ⟨H12, H13⟩, H14⟩ := hF
  have hpn := L.shift (v := c + d * x) (e := n) (r := (P.pow (c + d * x) (-n))⁻¹) (-1) 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_zero, mul_one])
  simp only [hpn.2, inv_inv]
  have hp1 := L.shift (v := f + g * x) (e := m + 1) (r := P.pow (f + g * x) m * (f + g
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := m + 1 + -1) (r := P.pow (f + g * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x) (e := n + -1) (r := P.pow (a + b * x) n * (a + b
      * x)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := n) (r := (P.pow (c + d * x) (-n))⁻¹) (-1) 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + -1) (r := (P.pow (c + d * x) (-n))⁻¹ * (c + d
      * x)⁻¹) (-1) (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp5.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : g * (m + 1) ≠ 0 := by
    rw [show g * (m + 1) = g * (m + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨hp1.1, mul_ne_zero ((L.pow.ne_zero _ _ H12)) ((L.pow.ne_zero _ _ H13))⟩, ⟨⟨⟨⟨hp1.1,
      ⟨H12, hp4.1, inv_ne_zero (right_ne_zero_of_mul (lc.ln_ne _ H14))⟩, H14⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H14 rfl⟩, ?_⟩
  have hx1 : P.pow (a + b * x) n ≠ 0 := (L.pow_ne H12)
  have hx2 : P.pow (c + d * x) (-n) ≠ 0 := (L.pow_ne H13)
  have hx3 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f + g * x) m = X1 at *
  generalize P.pow (a + b * x) n = X2 at *
  generalize P.pow (c + d * x) (-n) = X3 at *
  generalize I.ln (e * X2 * X3) = X4 at *
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

end

end OSR.Rubi
