module

public import OSR.Rubi.Chapter03.Section03_02_02.StatedRules001To019
import Mathlib.Data.String.Basic
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))) (.pow (.app2 .mul (.var "g") (.pow (.var "b") (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "i") (.pow (.var "d") (.int (-1)))) (.var "q"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "A", "B", "n", "p", "m", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0),
    .int (.var "m"),
    .int (.var "q"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19065
  description := "RUBI 3.2.2 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:3" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#3"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.body (rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.integrals[0]!).2 (rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ) = some (1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  rcases hvm : intValue? (env "m") with _ | m
  · have hp := hF.self_of_nhds
    rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,im2,im,io,i2,hvm] at hp
  rcases hvq : intValue? (env "q") with _ | q
  · have hp := hF.self_of_nhds
    rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,im2,im,io,i2,hvm,hvq] at hp
  rcases hvn : intValue? (env "n") with _ | n
  · have hp := hF.self_of_nhds
    rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,im2,im,io,i2,hvm,hvq,hvn] at hp
  rcases hvp : intValue? (env "p") with _ | p
  · have hp := hF.self_of_nhds
    rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at hp
  have g0 := hc _ (show rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[0]! ∈ rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at g0
  have g1 := hc _ (show rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[1]! ∈ rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at g1
  have g2 := hc _ (show rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[2]! ∈ rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at g2
  have g5 := hc _ (show rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[5]! ∈ rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at g5
  have g6 := hc _ (show rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[6]! ∈ rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im2,im,io,i2,hvm,hvq,hvn,hvp] at g6
  have em := (intValue?_eq_some_iff _ _).mp hvm
  have eq := (intValue?_eq_some_iff _ _).mp hvq
  have en := (intValue?_eq_some_iff _ _).mp hvn
  have ep := (intValue?_eq_some_iff _ _).mp hvp
  have isum : intValue? (env "m"+env "q"+1) = some (m+q+1) := (intValue?_eq_some_iff _ _).mpr (by rw [em,eq]; push_cast; ring)
  have isum2 : intValue? (env "m"+env "q"+2) = some (m+q+2) := (intValue?_eq_some_iff _ _).mpr (by rw [em,eq]; push_cast; ring)
  have pt := hF.self_of_nhds
  rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im2,im,io,i2,hvm,hvq,hvn,hvp,isum,isum2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let g := env "g"
  let h := env "h"
  let i := env "i"
  let A := env "A"
  let B := env "B"
  let D (x : ℝ) := c+d*x
  let U (x : ℝ) := (a+b*x)*(D x)⁻¹
  let H (u : ℝ) := b-d*u
  let N := b*c-a*d
  let G := g*b⁻¹
  let J := i*d⁻¹
  let L (u : ℝ) := (A + B*Real.log (e*u^n))^p
  change N≠0 at g0
  change b*f+ -(a*g)=0 at g1
  change d*h+ -(c*i)=0 at g2
  change b≠0 at g5
  change d≠0 at g6
  have dn : D t≠0 := pt.2.1.1.1
  obtain ⟨hN,hu,der,inverse,hinv⟩ := moebius_hasDerivAt_and_tendsto_inverse a b c d t dn g0
  change H (U t)*D t=N at hN
  change H (U t)≠0 at hu
  have nearH : ∀ᶠ u in 𝓝 (U t), H u≠0 := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  have transfer (C : ℝ → Prop) (h : ∀ᶠ x in 𝓝 t,C (U x)) : ∀ᶠ u in 𝓝 (U t), C u := by
    filter_upwards [inverse.eventually h,hinv] with u hh hi
    exact hi.1 ▸ hh
  have idF : f+g*t=(G*U t)*D t := by
    dsimp only [G,U]; field_simp [dn,g5]; clear * - g1; grobner
  have idJ : h+i*t=J*D t := by
    dsimp only [J,D]; field_simp [g6]; clear * - g2; grobner
  have gm (hm : m<0) : g≠0 ∧ U t≠0 := by
    have nz := pt.1.1 hm
    change f+g*t≠0 at nz
    rw [idF] at nz
    constructor
    · intro hz; exact nz (by simp [G,hz])
    · intro hz; exact nz (by simp [hz])
  have iq (hq : q<0) : i≠0 := by
    have nz := pt.1.2 hq
    change h+i*t≠0 at nz
    rw [idJ] at nz
    intro hz; exact nz (by simp [J,hz])
  have htN (hn : n<0) : U t≠0 := mul_ne_zero ((pt.2.1.1.2 hn).1) (inv_ne_zero dn)
  have hmN (hm : m<0) := continuousAt_id.eventually_ne (gm hm).2
  have hnN (hn : n<0) := continuousAt_id.eventually_ne (htN hn)
  have hlog := transfer (fun x => 0 < e*x^n) hF.2.1.2
  have hpN (hj : p<0) := transfer (fun u => A+B*Real.log (e*u^n)≠0) (hF.2.2 hj)
  have hden : ∀ᶠ u in 𝓝 (U t), (H u)^(m+q+2)≠0 := nearH.mono fun u nz => zpow_ne_zero _ nz
  refine ⟨⟨⟨fun _ => g0,g5,fun hm => ⟨(gm hm).1,g5⟩⟩,g6,fun hq => ⟨iq hq,g6⟩⟩,
    hF.2.1.1.1, ⟨⟨hmN,⟨hnN,hlog⟩,hpN⟩,fun _ => nearH,hden⟩,_,der,?_⟩
  change (f+g*t)^m*(h+i*t)^q*L (U t) =
    N^(m+q+1)*G^m*J^q*((U t)^m*L (U t)*((H (U t))^(m+q+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [idF,idJ,← hN]
  simp only [mul_zpow,zpow_add₀ hu,zpow_add₀ dn,zpow_ofNat]
  field_simp [hu,dn,zpow_ne_zero m hu,zpow_ne_zero q hu]

theorem rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.Holds .complex := by
  apply substitution_holds_with_constant_factor rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.body (rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.integrals[0]!).2 (rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im2 : intValue? (-2:ℂ) = some (-2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have io : intValue? (1:ℂ) = some (1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  rcases hvm : intValue? (env "m") with _ | m
  · have hp := hF.self_of_nhds
    rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.complex,im2,im,io,i2,hvm] at hp
  rcases hvq : intValue? (env "q") with _ | q
  · have hp := hF.self_of_nhds
    rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.complex,im2,im,io,i2,hvm,hvq] at hp
  rcases hvn : intValue? (env "n") with _ | n
  · have hp := hF.self_of_nhds
    rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.complex,im2,im,io,i2,hvm,hvq,hvn] at hp
  rcases hvp : intValue? (env "p") with _ | p
  · have hp := hF.self_of_nhds
    rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at hp
  have g0 := hc _ (show rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[0]! ∈ rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at g0
  have g1 := hc _ (show rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[1]! ∈ rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at g1
  have g2 := hc _ (show rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[2]! ∈ rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at g2
  have g5 := hc _ (show rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[5]! ∈ rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at g5
  have g6 := hc _ (show rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions[6]! ∈ rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate])
  rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,im2,im,io,i2,hvm,hvq,hvn,hvp] at g6
  have em := (intValue?_eq_some_iff _ _).mp hvm
  have eq := (intValue?_eq_some_iff _ _).mp hvq
  have en := (intValue?_eq_some_iff _ _).mp hvn
  have ep := (intValue?_eq_some_iff _ _).mp hvp
  have isum : intValue? (env "m"+env "q"+1) = some (m+q+1) := (intValue?_eq_some_iff _ _).mpr (by rw [em,eq]; push_cast; ring)
  have isum2 : intValue? (env "m"+env "q"+2) = some (m+q+2) := (intValue?_eq_some_iff _ _).mpr (by rw [em,eq]; push_cast; ring)
  have pt := hF.self_of_nhds
  rnorm [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.complex,im2,im,io,i2,hvm,hvq,hvn,hvp,isum,isum2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let g := env "g"
  let h := env "h"
  let i := env "i"
  let A := env "A"
  let B := env "B"
  let D (x : ℂ) := c+d*x
  let U (x : ℂ) := (a+b*x)*(D x)⁻¹
  let H (u : ℂ) := b-d*u
  let N := b*c-a*d
  let G := g*b⁻¹
  let J := i*d⁻¹
  let L (u : ℂ) := (A + B*Complex.log (e*u^n))^p
  change N≠0 at g0
  change b*f+ -(a*g)=0 at g1
  change d*h+ -(c*i)=0 at g2
  change b≠0 at g5
  change d≠0 at g6
  have dn : D t≠0 := pt.2.1.1.1
  obtain ⟨hN,hu,der,inverse,hinv⟩ := moebius_hasDerivAt_and_tendsto_inverse a b c d t dn g0
  change H (U t)*D t=N at hN
  change H (U t)≠0 at hu
  have nearH : ∀ᶠ u in 𝓝 (U t), H u≠0 := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  have transfer (C : ℂ → Prop) (h : ∀ᶠ x in 𝓝 t,C (U x)) : ∀ᶠ u in 𝓝 (U t), C u := by
    filter_upwards [inverse.eventually h,hinv] with u hh hi
    exact hi.1 ▸ hh
  have idF : f+g*t=(G*U t)*D t := by
    dsimp only [G,U]; field_simp [dn,g5]; clear * - g1; grobner
  have idJ : h+i*t=J*D t := by
    dsimp only [J,D]; field_simp [g6]; clear * - g2; grobner
  have gm (hm : m<0) : g≠0 ∧ U t≠0 := by
    have nz := pt.1.1 hm
    change f+g*t≠0 at nz
    rw [idF] at nz
    constructor
    · intro hz; exact nz (by simp [G,hz])
    · intro hz; exact nz (by simp [hz])
  have iq (hq : q<0) : i≠0 := by
    have nz := pt.1.2 hq
    change h+i*t≠0 at nz
    rw [idJ] at nz
    intro hz; exact nz (by simp [J,hz])
  have htN (hn : n<0) : U t≠0 := mul_ne_zero ((pt.2.1.1.2 hn).1) (inv_ne_zero dn)
  have hmN (hm : m<0) := continuousAt_id.eventually_ne (gm hm).2
  have hnN (hn : n<0) := continuousAt_id.eventually_ne (htN hn)
  have hlog := transfer (fun x => x^n≠0) hF.2.1.2.2
  have hpN (hj : p<0) := transfer (fun u => A+B*Complex.log (e*u^n)≠0) (hF.2.2 hj)
  have hden : ∀ᶠ u in 𝓝 (U t), (H u)^(m+q+2)≠0 := nearH.mono fun u nz => zpow_ne_zero _ nz
  refine ⟨⟨⟨fun _ => g0,g5,fun hm => ⟨(gm hm).1,g5⟩⟩,g6,fun hq => ⟨iq hq,g6⟩⟩,
    hF.2.1.1.1, ⟨⟨hmN,⟨hnN,pt.2.1.2.1,hlog⟩,hpN⟩,fun _ => nearH,hden⟩,_,der,?_⟩
  change (f+g*t)^m*(h+i*t)^q*L (U t) =
    N^(m+q+1)*G^m*J^q*((U t)^m*L (U t)*((H (U t))^(m+q+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [idF,idJ,← hN]
  simp only [mul_zpow,zpow_add₀ hu,zpow_add₀ dn,zpow_ofNat]
  field_simp [hu,dn,zpow_ne_zero m hu,zpow_ne_zero q hu]

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex_integer_exponents : rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate]) (by simp)
    rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real_integer_exponents : rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate]) (by simp)
    rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real_integer_exponents
