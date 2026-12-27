module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Lemma
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_03.Lemmas
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Tangent
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_01_02Rule024SecOverLinearInTanSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19301
  description := "RUBI 4.3.1.2 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:24" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#24"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate.body (rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate.integrals[0]!).2
    (rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrSelf rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have gf := hc _ (show rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate.conditions[1]! ∈ rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate.conditions by simp [rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate])
  rnorm [rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate,Condition.Holds,Defined,eval] at gf
  have ht := hF.self_of_nhds
  rnorm [rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im,i2,RealFunctions.sec] at hF ht ⊢
  let z (w : ℝ) := env "e"+env "f"*w
  let U := env "a"*Real.cos (z t)+env "b"*Real.sin (z t)
  let V (w : ℝ) := env "b"*Real.cos (z w)+ -(env "a"*Real.sin (z w))
  have hcos : Real.cos (z t) ≠ 0 := by tauto
  have nearcos : ∀ᶠ w in 𝓝 t, Real.cos (z w) ≠ 0 := by tauto
  have denom : env "a"+env "b"*Real.tan (z t) ≠ 0 := by tauto
  have fac : U = (env "a"+env "b"*Real.tan (z t))*Real.cos (z t) := by
    dsimp [U]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]
  have hU : U ≠ 0 := fac ▸ mul_ne_zero denom hcos
  have iden : env "a"^2+env "b"^2+ -(V t)^2 = U^2 := by
    dsimp [U,V]
    linear_combination -(env "a"^2+env "b"^2)*(Real.sin_sq_add_cos_sq (z t))
  have hV (w : ℝ) (hw : Real.cos (z w) ≠ 0) :
      (env "b"+ -(env "a"*Real.tan (z w)))*Real.cos (z w) = V w := by
    dsimp [V]; rw [Real.tan_eq_sin_div_cos]; field_simp [hw]
  have near : ∀ᶠ w in 𝓝 (V t), env "a"^2+env "b"^2+ -w^2≠0 :=
    (continuousAt_const.add (continuousAt_id.pow 2).neg).eventually_ne
      (show env "a"^2+env "b"^2+ -(V t)^2≠0 by rw [iden]; exact pow_ne_zero _ hU)
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have dV := (((Real.hasDerivAt_cos (z t)).comp t dz).const_mul (env "b")).add
    ((((Real.hasDerivAt_sin (z t)).comp t dz).const_mul (env "a")).neg)
  have actual := dV.congr_of_eventuallyEq (nearcos.mono fun w hw => hV w hw)
  have hn : ∀ᶠ w in 𝓝 ((env "b"+ -(env "a"*Real.tan (z t)))*Real.cos (z t)), env "a"^2+env "b"^2+ -w^2≠0 := by rwa [hV t hcos]
  refine ⟨gf, nearcos, hn, _, actual, ?_⟩
  change (Real.cos (z t))⁻¹*(env "a"+env "b"*Real.tan (z t))⁻¹ = -((env "f")⁻¹*(env "a"^2+env "b"^2+ -((env "b"+ -(env "a"*Real.tan (z t)))*Real.cos (z t))^2)⁻¹*_)
  rw [hV t hcos, iden]
  have slope : env "b"*(-Real.sin (z t)*(env "f"*1))+ -(env "a"*(Real.cos (z t)*(env "f"*1))) = -(U*env "f") := by dsimp [U]; ring
  rw [slope, fac]
  field_simp [gf,hcos,denom]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

lemma Section04_03_01_02.reciprocal_square_power (c:ℝ) (k:ℤ) (hc:c≠0) :
    (c⁻¹^2)^(k-1)*(c⁻¹^2)=(c^(2*k))⁻¹ := by
  rw [← zpow_add_one₀ (pow_ne_zero 2 (inv_ne_zero hc)), show k-1+1=k by omega, zpow_mul]
  simp

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.var "x")) (.var "n")) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.pow (.var "b") (.int 2)) (.int (-1))))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))))]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["a", "b", "e", "f", "n", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.var "b") (.var "f")) (.int 0)]
  priority := 19366
  description := "RUBI 4.3.1.2 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:21" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#21"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.body (rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.integrals[0]!).2 (rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrSelf rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _|km
  · have ht := hF.self_of_nhds
    rn [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,hm] at ht
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rn [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,hn] at ht
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g1 := hc _ (show rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.conditions[1]! ∈ rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.conditions by simp [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate])
  rn [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,Condition.Holds,em,en] at g1
  have g2 := hc _ (show rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.conditions[2]! ∈ rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.conditions by simp [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate])
  rn [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,Condition.Holds,em,en] at g2
  obtain ⟨k,hk⟩ := g1
  have ek := (intValue?_eq_some_iff _ _).1 hk
  have hmrel : km=2*k := by
    have eq : (km:ℝ) = 2*(k:ℝ) := by linarith only [ek]
    exact_mod_cast eq
  have hkpred : intValue? (((km:ℝ)*(1/2:ℝ)) + -1) = some (k-1) := (intValue?_eq_some_iff _ _).2 (by rw [ek]; push_cast; ring)
  let z := env "e"+env "f"*t
  have ht := hF.self_of_nhds
  rn [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,em,en] at ht
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have co : Real.cos z≠0 := by tauto
  have Q : 1+Real.tan z^2=(Real.cos z)⁻¹^2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [co]; linear_combination Real.sin_sq_add_cos_sq z
  have dzT := (Real.hasDerivAt_tan co).comp t dz
  have qb (u:ℝ) : 1+u^2*((env "b")^2)⁻¹≠0 := by positivity
  have v : kn<0 → env "a"+env "b"*Real.tan z≠0 := by tauto
  have nearV : kn<0 → ∀ᶠ u in 𝓝 (env "b"*Real.tan z), env "a"+u≠0 := fun neg =>
    (continuousAt_const.add continuousAt_id).eventually_ne (v neg)
  have nearZ : ∀ᶠ w in 𝓝 t, Real.cos (env "e"+env "f"*w)≠0 := by
    filter_upwards [hF] with w hw
    rn [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,em,en] at hw
    tauto
  rn [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,RealFunctions.sec,RealFunctions.csc,leftFactorOrSelf,em,en,hk,hkpred]
  refine ⟨g2,nearZ,⟨nearV,g2.1, fun _ => Eventually.of_forall qb⟩,_,dzT.const_mul (env "b"),?_⟩
  have equiv : 1+(env "b"*Real.tan z)^2*(env "b"^2)⁻¹ = 1+Real.tan z^2 := by field_simp [g2.1]
  change (Real.cos z^km)⁻¹*_ = (env "f")⁻¹*(env "b")⁻¹*(_*(1+(env "b"*Real.tan z)^2*(env "b"^2)⁻¹)^(k-1))*(env "b"*(1/Real.cos z^2*(env "f"*1)))
  rw [equiv,Q]
  have eq := Section04_03_01_02.reciprocal_square_power (Real.cos z) k co
  rw [←hmrel] at eq
  rw [←eq]
  field_simp [co,g2.1,g2.2]

end

section
open OSR OSR.Calculus

/-- The extra guard licenses the explicit reciprocal in the original result. -/
def rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate : CalculusRule := { rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion with
  id := rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)), (.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))), (.gt (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion_integrand_eq_result_algebraically (a b z q w : ℝ) (hb : b ≠ 0) (hL : a+b*z ≠ 0) (circle : q^2=1+z^2) :
    ((w*q^2)*((a+(b*z)))⁻¹) =
      ((((-1)*((b^2))⁻¹)*(w*(a+(((-1)*b)*z))))+((((a^2)+(b^2))*((b^2))⁻¹)*(w*((a+(b*z)))⁻¹))) := by
  simp only [circle]
  generalize heL : a+b*z = L at hL ⊢
  field_simp [hb, hL]
  subst L
  ring

theorem rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion_integrand_eq_result_algebraically (a b z q w : ℝ) (hD : a^2+b^2 ≠ 0) (hL : a+b*z ≠ 0) (circle : q^2=1+z^2) :
    (w*((a+(b*z)))⁻¹) =
      (((1*(((a^2)+(b^2)))⁻¹)*(w*(a+(((-1)*b)*z))))+(((b^2)*(((a^2)+(b^2)))⁻¹)*((w*q^2)*((a+(b*z)))⁻¹))) := by
  simp only [circle]
  generalize heL : a+b*z = L at hL ⊢
  generalize heD : a^2+b^2 = D at hD ⊢
  field_simp [hD, hL]
  subst L D
  ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate_holds_real_integer_exponents : rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate.Holds .real := by
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion.body (rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion.integrals[0]!).2 (rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummandOrZero rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion.result) (Section04.leftFactorOfSecondSummandOrZero rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion.result) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion.conditions[0]! ∈ rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate.conditions by simp [rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion, rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate])
  norm_num [rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real] at guardD
  have repair := guards _ (show rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate.conditions.getLast! ∈ rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate.conditions by simp [rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion,rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate])
  norm_num [rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion,rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real] at repair
  norm_num [rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion, rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨hc,m,hm,_⟩,_,hl⟩ := source
  have hmVal := (intValue?_eq_some_iff _ _).1 hm
  have hmShift : intValue? (env "m" + (-2:ℝ)) = some (m+(-2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hmVal]; push_cast; ring)
  have mStep : ((Real.cos (env "e" + env "f" * t))⁻¹)^m = ((Real.cos (env "e" + env "f" * t))⁻¹)^(m+(-2))*((Real.cos (env "e" + env "f" * t))⁻¹)^2 := by
    convert Toolkit.real_zpow_add_natCast_of_defined ((Real.cos (env "e" + env "f" * t))⁻¹) (m+(-2)) 2 (fun _ => inv_ne_zero hc) using 1
    norm_num
  have algebra := rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion_integrand_eq_result_algebraically (env "a") (env "b") (Real.tan (env "e" + env "f" * t)) ((Real.cos (env "e" + env "f" * t))⁻¹) (((Real.cos (env "e" + env "f" * t))⁻¹)^(m+(-2))) repair hl (by rw [Real.tan_eq_sin_div_cos]; field_simp [hc]; nlinarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion, rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow,hm,hmShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at mStep
  and_intros <;> first | (solve | simpa only [mStep,pow_one] using identity) | (solve | tauto)

theorem rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion_holds_real_integer_exponents : rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion.Holds .real := by
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion.body (rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion.integrals[0]!).2 (rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummandOrZero rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion.result) (Section04.leftFactorOfSecondSummandOrZero rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion.result) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion.conditions[0]! ∈ rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion.conditions by simp [rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion])
  norm_num [rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real] at guardD
  norm_num [rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨hc,m,hm,_⟩,_,hl⟩ := source
  have hmVal := (intValue?_eq_some_iff _ _).1 hm
  have hmShift : intValue? (env "m" + (2:ℝ)) = some (m+(2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hmVal]; push_cast; ring)
  have mStep := Toolkit.real_zpow_add_natCast_of_defined ((Real.cos (env "e" + env "f" * t))⁻¹) m 2 (fun _ => inv_ne_zero hc)
  have algebra := rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion_integrand_eq_result_algebraically (env "a") (env "b") (Real.tan (env "e" + env "f" * t)) ((Real.cos (env "e" + env "f" * t))⁻¹) (((Real.cos (env "e" + env "f" * t))⁻¹)^m)  guardD hl (by rw [Real.tan_eq_sin_div_cos]; field_simp [hc]; nlinarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow,hm,hmShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at mStep
  and_intros <;> first | (solve | simpa only [mStep,pow_one] using identity) | (solve | tauto)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_03_01_02Version4_16Rule023SecPowerTimesSquareOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.1.2 #21: rewriting as another integral. -/
theorem rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (one_tan : ∀ z, I.tanDefined z → 1 + I.tan z ^ 2 ≠ 0 ∧ I.fn .sec z ^ 2 = 1 + I.tan z ^ 2) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.conditions
      rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.body
      rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.result rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.integrals
        rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨k, hk⟩, hb, hf⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  have hm : m = ((2 * k : ℤ) : 𝕜) := by
    push_cast
    rw [← hk]
    field_simp
  have hb1 : ∀ᶠ x in 𝓝 t, I.tanDefined (e + f * x) := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.tan (e + f * x)) n := by tauto
  obtain ⟨h0, hse⟩ := one_tan _ hb1.self_of_nhds
  have hd := tand e f t hb1.self_of_nhds
  have h2 : P.powDefined (a + 1 * (b * I.tan (e + f * t))) n := by simpa using hb2.self_of_nhds
  have e1 : 1 + (b * I.tan (e + f * t)) ^ 2 * (b ^ 2)⁻¹ = 1 + I.tan (e + f * t) ^ 2 := by
    field_simp
  have e2 : m * 2⁻¹ + -1 = ((k - 1 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have hc : ContinuousAt (fun x => 1 + x ^ 2 * (b ^ 2)⁻¹) (b * I.tan (e + f * t)) := by fun_prop
  refine ⟨⟨hb1, by simpa using K.defined_affine_nhds h2, Or.inl (pow_ne_zero 2 hb),
    (hc.eventually_ne (e1.symm ▸ h0)).mono fun x h => e2 ▸ K.int_defined _ _ h⟩,
    fun Φ h1 => ⟨Or.inl ⟨hb, hf⟩, ?_⟩⟩
  refine ((h1.comp t (hd.const_mul b)).const_mul _).congr_deriv ?_
  rw [e1, e2, hm, K.pow_int, K.pow_int, zpow_mul, zpow_sub_one₀ h0]
  norm_cast
  rw [hse]
  field_simp

theorem rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_holds_real : rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear Section04_03.real_sec_sq_eq_one_add_tan_sq

theorem rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_holds_off_all_cuts : rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear
    Section04_03.complex_sec_sq_eq_one_add_tan_sq

theorem rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_holds_complex : rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion_holds_real_integer_exponents : rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate) rfl []
    (by simp [rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion, rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate]) (by simp)
    rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution_holds_complex : rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution, rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution_holds_real : rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution, rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution_holds_real_integer_exponents : rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution, rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_01_02Rule024SecOverLinearInTanSubstitution_holds_real_integer_exponents : rubi04_03_01_02Rule024SecOverLinearInTanSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_01_02Rule024SecOverLinearInTanSubstitution, rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate]) (by simp)
    rubi04_03_01_02Rule024SecOverLinearInTanSubstitutionNondegenerate_holds_real_integer_exponents
