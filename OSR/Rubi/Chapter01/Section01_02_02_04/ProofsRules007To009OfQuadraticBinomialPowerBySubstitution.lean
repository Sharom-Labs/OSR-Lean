module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To022OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.TrinomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.conditions rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.body rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.result rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.integrals rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp] at h
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u)+(env "c"*(u^2)))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "b"*u)+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [near0,near1] with u d0 d1
      simplifyExpr [rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp]
      ring

theorem rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_real_integer_exponents : rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.Holds .real := rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.Holds .complex := rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.conditions rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.body rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.result rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.integrals rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp] at h
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "c"*(u^2)))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [near0,near1] with u d0 d1
      simplifyExpr [rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hq,hp]
      ring

theorem rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_real_integer_exponents : rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.Holds .real := rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.Holds .complex := rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.conditions rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.body rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.result rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.integrals rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Toolkit.exists_odd_of_half_pred_isInteger I env (guards (.int Toolkit.halfOfMMinusOne) (by simp [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Toolkit.halfOfMMinusOne]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq] at h
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "d"+(env "e"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "d"+(env "e"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u)+(env "c"*(u^2)))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "b"*u)+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1] with u wdom d0 d1
      simplifyExpr [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hq,hp]
      rw [← Toolkit.sq_zpow_mul_self j t avoid]
      ring

theorem rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_real_integer_exponents : rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.Holds .real := rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.Holds .complex := rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Release #7: the substitution `u = x^2`. -/
theorem rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.conditions rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.body
      rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.result rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.integrals
      rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.substs := by
  intro env _ t hF
  simp [rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q"
    = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨hD, hQ⟩ := hF
  have hq : a + b * t ^ 2 + c * (t ^ 2) ^ 2 = a + b * t ^ 2 + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + b * x + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  rw [hq]
  field_simp

theorem rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_real : rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_complex : rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule007XTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Release #8: the substitution `u = x^2`. -/
theorem rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.conditions rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.body
      rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.result rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.integrals
      rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.substs := by
  intro env _ t hF
  simp [rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨hD, hQ⟩ := hF
  have hq : a + c * (t ^ 2) ^ 2 = a + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  rw [hq]
  field_simp

theorem rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_real : rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_complex : rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule008XTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Release #9: the substitution `u = x^2`. -/
theorem rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.conditions rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.body
      rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.result rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.integrals
      rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p"
    = p, env "q" = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  obtain ⟨⟨hX, hD⟩, hQ⟩ := hF
  have hq : a + b * t ^ 2 + c * (t ^ 2) ^ 2 = a + b * t ^ 2 + c * t ^ 4 := by ring
  have hD2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (d + e * x) q :=
    K.defined_affine_nhds hD.self_of_nhds
  have hQ2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined (a + b * x + c * x ^ 2) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x + c * x ^ 2) (t ^ 2) := by fun_prop
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [hq] using hQ.self_of_nhds))
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have hk' := (I.toInt?_eq _ _).1 hk
  have hX2 : ∀ᶠ x in 𝓝 (t ^ 2), P.powDefined x ((m + -1) * 2⁻¹) := by
    rw [hk']; exact K.defined_intCast_nhds_of_ne_zero (pow_ne_zero 2 ht) k
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  have hsq : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert ((hΦ.comp t hsq).const_mul (2 : 𝕜)⁻¹) using 1
  · rfl
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast at hk' ⊢
    field_simp at hk'
    linear_combination hk'
  rw [hk', hm, K.pow_int, K.pow_int, zpow_add₀ ht, zpow_mul, hq]
  simp only [zpow_ofNat]
  field_simp

theorem rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_real : rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_complex : rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule009XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
