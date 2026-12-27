module

public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules001To025
import Mathlib.Data.String.Basic
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.SummandsAndFactors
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

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real_integer_exponents : rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate]) (by simp)
    rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real_integer_exponents
