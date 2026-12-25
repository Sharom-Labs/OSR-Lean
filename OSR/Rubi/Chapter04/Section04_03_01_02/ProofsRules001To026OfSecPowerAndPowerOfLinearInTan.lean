module

public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Lemma
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_03.Lemmas
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Syntax
import OSR.Toolkit.Tangent
import OSR.Toolkit.TrigReduction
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
open OSR OSR.Calculus Filter Topology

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.app2 .mul (.var "a") (.var "I1")))
  integrals := [("I1", (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")))]
  independent := ["a", "b", "d", "e", "f", "m"]
  conditions := [.or (.int (.app2 .mul (.int 2) (.var "m"))) (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)),
    .ne (.app2 .mul (.var "f") (.var "m")) (.int 0)]
  priority := 18310
  description := "RUBI 4.3.1.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:1" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#1"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.body (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.integrals[0]!).2 (.var "a") (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  have idx0 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8
  have guard1 := hcs (rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.conditions[1]!) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate])
  norm_num [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8] at guard1

  have h0 := hF.self_of_nhds
  norm_num [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "d" * (RealFunctions.sec (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
  have power0_1 : (env "d" * (RealFunctions.sec (env "e" + (env "f" * t))))^m = (env "d" * (RealFunctions.sec (env "e" + (env "f" * t))))^(m + (-1)) * (env "d" * (RealFunctions.sec (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.sec (env "e" + (env "f" * t))))^exponent)
      (show m = (m + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.sec (env "e" + (env "f" * t)))) (m + (-1)) 1 dom0)
  try simp only [power0_1]
  generalize (env "d" * (RealFunctions.sec (env "e" + (env "f" * t))))^(m + (-1)) = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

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
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_03_01_02Version4_16Rule023SecPowerTimesSquareOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.1.2 #1: rewriting as another integral. -/
theorem rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.conditions
      rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.body
      rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.result rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  generalize P.pow (d * I.fn UnaryOperation.sec (e + f * t)) m = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  field_simp
  clear hn1 hn2 hb20 hb2c tri hc0
  grind

theorem rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_real : rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_complex : rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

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

theorem rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_holds_complex : rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear
    Section04_03.complex_sec_sq_eq_one_add_tan_sq

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution.x rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution.conditions rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution.body rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution.result
      rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution.integrals rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have he : env "a" ^ 2 + env "b" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 0) rfl)).2.2
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have h0m : env "m" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.mul (.mul (.pow_int (z := 2 * jm - 2) K
      (.var (m := "a") (by decide) (by decide)) h0a (.add (.var (m := "m") (by decide) (by decide))
      (.mul (.int (-1)) (.int 2))) (by
          rw [hm]
          push_cast
          ring))
      (.var (m := "b") (by decide) (by decide))) (.var (m := "f") (by decide) (by decide)))
      (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ h0a) h0b) h0f)))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.tan u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.tan
      w) hφ0) ▸ K.base_ne_zero_of_pow_defined (m := "n") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨hcos, hcos, (env "a" + env "b" * I.tan u), (env "a"), 1, hr0, h0a, one_ne_zero, by rw
      [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, -2 * jm + 2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jm + 2 : ℤ) = ((env "a") ^ (2 * jm - 2 : ℤ))⁻¹ * (env "a") ^ (0 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0a]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.tan u) (env "b" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.tan u) "x" = env "b" * I.tan u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.tan u := congrArg (fun w => env
      "b" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (env "a" + (((-1 : ℤ) : 𝕜) * (env "b" * I.tan u))) = N.monomial (-1) 2 (-2) 0 :=
      N.mon_of_mul ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat]
          linear_combination -I.tan u ^ 2 * he)
      hq
    have g2 : (env "a" + (env "b" * I.tan u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg2 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.tan w))) hφ).trans g2
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_left (.mul_power_left (m := "m") K vsec hm (.shift_exponent (m := "n") (z := jm - 1) K (.app2
      _ (S.var (by decide)) (.expression_to_variable (hT.trans hy.symm))) vg2 ⟨⟨trivial, ⟨trivial, ((ConstantValue.inv K
      (.int 2) (by norm_num)) _ (.update (x := "x") (N := "I1") _)).1⟩⟩, ⟨trivial, trivial⟩⟩ (show
      ((env "n" + (env "m" * P.pow (((2 : ℤ) : 𝕜)) ((-1 : ℤ) : 𝕜))) + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) :
      𝕜))) = env "n" + ((jm - 1 : ℤ) : 𝕜) from (by
          rw [hm]
          push_cast
          rw [K.pow_neg_one]
          ring))))
      (.pow K ⟨⟨trivial, ⟨trivial, trivial⟩⟩, g1⟩ (.add (.half K (S.hasIntegerValue_variable (m := "m") hm (by
      decide)) (jm) (by ring)) (.mul (.lit (-1)) (.lit 1))))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution .complex :=
  rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction.conditions rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction.body rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction.result rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, hq2, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (-1) * 2 * n := by linear_combination 2 * hq2
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := ((-1) * 2 * n) + -1) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((-1) * 2 * n) * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .sec (e + f * x)) (e := ((-1) * 2 * n) + 2) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((-1) * 2 * n) * (d * I.fn .sec (e + f * x)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨H6, hp3.1⟩, H8, hp4.1⟩, ⟨⟨⟨⟨⟨H6, H7⟩, H8, H9⟩, mul_ne_zero (mul_ne_zero (H4) (H2))
      (H3)⟩, mul_ne_zero (by norm_num) (pow_ne_zero _ (H1))⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H6 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      ((-1) * 2 * n) * b ^ 2) / (2 * a * (a + b * I.tan (e + f * x)))) (L.fn.tan_sq_sec
      (L.fn.sec_ne _ H6)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      ((-1) * 2 * n) * (I.fn .sec (e + f * x) ^ 2 - 2)) / (2 * a * (a + b * I.tan
      (e + f * x)))) hq1 ?_
  have hx1 : n ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  have hx3 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) n = X3 at *
  generalize P.pow (d * X1) ((-1) * 2 * n) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction_holds_complex : rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction.HoldsForAllExponents .complex := rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction.conditions rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction.body rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction.result rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (-1) * 2 * n := by linear_combination 2 * hq2
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := ((-1) * 2 * n) + -1 * 2) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((-1) * 2 * n) * ((d * I.fn .sec (e + f * x)) ^ 2)⁻¹) 1
      (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .sec (e + f * x)) (e := ((-1) * 2 * n) + -1 * 2 + -1) (r :=
      P.pow (d * I.fn .sec (e + f * x)) ((-1) * 2 * n) * ((d * I.fn .sec (e + f * x)) ^ 3)⁻¹) 1
      (-3) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * f * (((-1) * 2 * n) + -1 * 2) ≠ 0 := by
    rw [show b * f * (((-1) * 2 * n) + -1 * 2) = (-2) * b * f * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H2)) (hn1)
  refine ⟨⟨⟨H6, hp1.1⟩, H8, hp2.1⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, H8, hp2.1⟩, hn2⟩, H4⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      ((-1) * 2 * n)) / I.fn .sec (e + f * x) ^ 2) (L.fn.tan_sq_sec (L.fn.sec_ne _ H6)) ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec
      (e + f * x)) ((-1) * 2 * n) * I.tan (e + f * x)) / (a * b * I.fn .sec (e + f * x) ^ 2)) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  have hn3 : ((-1) * 2 * n) + -1 * 2 ≠ 0 := by
    rw [show ((-1) * 2 * n) + -1 * 2 = (-2) * (n + 1) by ring]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) n = X3 at *
  generalize P.pow (d * X1) ((-1) * 2 * n) = X4 at *
  generalize eD1 : ((-1) * 2 * n) + -1 * 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction_holds_complex : rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction.HoldsForAllExponents .complex := rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction.conditions rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction.body rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction.result rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (-1) * 2 * n + 2 * (k1 : 𝕜) + 2 := by linear_combination 2 * hi1
  have hv1 : n - 2 * (k1 : 𝕜) - 1 ≠ 0 := fun h => Ho1 (by
      exact ⟨2 * k1 + 1, by push_cast; linear_combination h⟩)
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (-1) * 2 * n + 2 * (k1 : 𝕜) + 2 + -1)
      (r := P.pow (d * I.fn .sec (e + f * x)) ((-1) * 2 * n + 2 * (k1 : 𝕜) + 2) * (d * I.fn .sec
      (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) n * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : f * ((-1) * 2 * n + 2 * (k1 : 𝕜) + 2 + n + -1 * 1) ≠ 0 := by
    rw [show f * ((-1) * 2 * n + 2 * (k1 : 𝕜) + 2 + n + -1 * 1) = (-1) * f * (n - 2 *
        (k1 : 𝕜) - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hv1)
  have hn2 : (-1) * 2 * n + 2 * (k1 : 𝕜) + 2 + n + -1 * 1 ≠ 0 := fun h => hv1
      (by linear_combination -h)
  refine ⟨⟨⟨H6, H7⟩, H8, hp1.1⟩, ⟨⟨⟨⟨⟨H6, H7⟩, H8, hp1.1⟩, hn1⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      ((-1) * 2 * n + 2 * (k1 : 𝕜) + 2) * (n - 1))) / ((n - 2 * (k1 : 𝕜) - 1) * (a + b * I.tan
      (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  rw [show n - 2 * (k1 : 𝕜) - 1 = -1 * ((-1) * 2 * n + 2 * (k1 : 𝕜) + 2 + n + -1 * 1) by ring]
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) n = X3 at *
  generalize P.pow (d * X1) ((-1) * 2 * n + 2 * (k1 : 𝕜) + 2) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : (-1) * 2 * n + 2 * (k1 : 𝕜) + 2 + n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction_holds_complex : rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction.HoldsForAllExponents .complex := rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction.conditions rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction.body rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction.result rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, Hg1, Ho1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k2 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (k1 : 𝕜) / 2 + 2) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .sec (e + f * x)) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k2 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 1 2 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * f * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show a * f * ((k1 : 𝕜) / 2) = (a * f * (k1 : 𝕜)) / (2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)) (by norm_num)
  have hn3 : (k1 : 𝕜) / 2 * d ^ 2 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 * d ^ 2 = ((k1 : 𝕜) * d ^ 2) / (2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (pow_ne_zero _ H1)) (by norm_num)
  refine ⟨⟨⟨H5, hp3.1⟩, H7, hp4.1⟩, ⟨⟨⟨⟨⟨H5, H6⟩, H7, H8⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H5 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * P.pow (d * I.fn .sec
      (e + f * x)) ((k1 : 𝕜) / 2) * b ^ 2 * ((k1 : 𝕜) + (k2 : 𝕜))) / (a * (k1 : 𝕜) * (a + b * I.tan
      (e + f * x)))) (L.fn.tan_sq_sec (L.fn.sec_ne _ H5)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * P.pow (d * I.fn .sec
      (e + f * x)) ((k1 : 𝕜) / 2) * (I.fn .sec (e + f * x) ^ 2 * (k1 : 𝕜) + I.fn .sec
      (e + f * x) ^ 2 * (k2 : 𝕜) - (k1 : 𝕜))) / (a * (k1 : 𝕜) * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H5)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X3 at *
  generalize P.pow (a + b * X2) ((k2 : 𝕜) / 2) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction_holds_complex : rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction.HoldsForAllExponents .complex := rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction.conditions rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction.body rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction.result rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, Hg1, H1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k2 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k2 : 𝕜) / 2 + -1 * 1 + -1) (r :=
      P.pow (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1
      (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H7, H8⟩, H9, hp1.1⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp1.1⟩, mul_ne_zero (H3) (H1)⟩, H1⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H9 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * P.pow (d * I.fn .sec
      (e + f * x)) ((k1 : 𝕜) / 2) * ((k2 : 𝕜) - 2)) / (((k1 : 𝕜) + (k2 : 𝕜) - 2) * (a + b * I.tan
      (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H7)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  rw [show (k1 : 𝕜) + (k2 : 𝕜) - 2 = 2 * ((k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + -1 * 1) by ring]
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X3 at *
  generalize P.pow (a + b * X2) ((k2 : 𝕜) / 2) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction_holds_complex : rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction.HoldsForAllExponents .complex := rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction.conditions rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction.body rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction.result rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, Ho1, Ho2, -, H1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((k1 : 𝕜) / 2) * ((d * I.fn .sec (e + f * x)) ^ 2)⁻¹) 1
      (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.tan (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 2 + -1) (r :=
      P.pow (d * I.fn .sec (e + f * x)) ((k1 : 𝕜) / 2) * ((d * I.fn .sec (e + f * x)) ^ 3)⁻¹) 1
      (-3) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2)) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨H6, hp1.1⟩, H8, hp2.1⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, H8, hp2.1⟩, mul_ne_zero (mul_ne_zero (H5)
      (H3)) (H1)⟩, mul_ne_zero (H4) (H1)⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H6 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * P.pow (d * I.fn .sec
      (e + f * x)) ((k1 : 𝕜) / 2)) / I.fn .sec (e + f * x) ^ 2) (L.fn.tan_sq_sec
      (L.fn.sec_ne _ H6)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * P.pow (d * I.fn .sec
      (e + f * x)) ((k1 : 𝕜) / 2) * I.tan (e + f * x) * ((k1 : 𝕜) - 4)) / (a * b * I.fn .sec
      (e + f * x) ^ 2 * ((k1 : 𝕜) + (k2 : 𝕜) - 2))) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H6)
  rw [show (k1 : 𝕜) + (k2 : 𝕜) - 2 = 2 * ((k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + -1 * 1) by ring]
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X3 at *
  generalize P.pow (a + b * X2) ((k2 : 𝕜) / 2) = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + -1 * 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction_holds_complex : rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction.HoldsForAllExponents .complex := rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction.conditions rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction.body rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction.result rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, Ho1, H1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k2 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.tan (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H7, H8⟩, H9, hp3.1⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, H10⟩, mul_ne_zero (mul_ne_zero (H6) (H3)) (H1)⟩,
      mul_ne_zero (H5) (H1)⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H9 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * P.pow (d * I.fn .sec
      (e + f * x)) ((k1 : 𝕜) / 2) * (a ^ 2 + b ^ 2) * ((k1 : 𝕜) + (k2 : 𝕜))) / (a * ((k1 : 𝕜) + 2 *
      (k2 : 𝕜)) * (a + b * I.tan (e + f * x)))) (L.fn.tan_sq_sec (L.fn.sec_ne _ H7)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) ((k2 : 𝕜) / 2) * P.pow (d * I.fn .sec
      (e + f * x)) ((k1 : 𝕜) / 2) * (a * I.tan (e + f * x) * (k1 : 𝕜) + b * I.fn .sec
      (e + f * x) ^ 2 * (k1 : 𝕜) + b * I.fn .sec (e + f * x) ^ 2 * (k2 : 𝕜) - b * (k1 : 𝕜) - b *
      (k2 : 𝕜))) / (a * b * ((k1 : 𝕜) + 2 * (k2 : 𝕜)) * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H7)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  rw [show (k1 : 𝕜) + 2 * (k2 : 𝕜) = 2 * ((k1 : 𝕜) / 2 + 2 * ((k2 : 𝕜) / 2)) by ring]
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X3 at *
  generalize P.pow (a + b * X2) ((k2 : 𝕜) / 2) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + 2 * ((k2 : 𝕜) / 2) = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction_holds_complex : rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction.HoldsForAllExponents .complex := rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReduction.conditions rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReduction.body rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReduction.result rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) + 1 := by linear_combination hi1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .sec (e + f * x)) (e := -n + (k1 : 𝕜) + 1 + -1) (r := P.pow
      (d * I.fn .sec (e + f * x)) (-n + (k1 : 𝕜) + 1) * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) n * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H7, H8⟩, H9, hp1.1⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp1.1⟩, mul_ne_zero (H2)
      ((L.root_of_pos _ Hg1).2)⟩, (L.root_of_pos _ Hg1).2⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H7 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H9 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      (-n + (k1 : 𝕜) + 1) * (n - 1)) / ((k1 : 𝕜) * (a + b * I.tan (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H7)
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h => (L.root_of_pos _ Hg1).2 (by linear_combination h)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx3 : -n + (k1 : 𝕜) + 1 + n + -1 * 1 ≠ 0 := (L.root_of_pos _ Hg1).2
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) n = X3 at *
  generalize P.pow (d * X1) (-n + (k1 : 𝕜) + 1) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : -n + (k1 : 𝕜) + 1 + n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReduction_holds_complex : rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReduction.HoldsForAllExponents .complex := rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReduction.conditions rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReduction.body rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReduction.result rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := -n + (k1 : 𝕜) + -1) (r := P.pow
      (d * I.fn .sec (e + f * x)) (-n + (k1 : 𝕜)) * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H8, H9⟩, H10, hp3.1⟩, ⟨⟨⟨⟨⟨H8, H9⟩, H10, H11⟩, mul_ne_zero (mul_ne_zero (H6) (H3))
      (H1)⟩, mul_ne_zero (H5) (H1)⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H8 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H10 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      (-n + (k1 : 𝕜)) * (k1 : 𝕜) * (a ^ 2 + b ^ 2)) / (a * (n + (k1 : 𝕜)) * (a + b * I.tan
      (e + f * x)))) (L.fn.tan_sq_sec (L.fn.sec_ne _ H8)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      (-n + (k1 : 𝕜)) * (a * n * I.tan (e + f * x) - a * I.tan (e + f * x) *
      (k1 : 𝕜) - b * I.fn .sec (e + f * x) ^ 2 * (k1 : 𝕜) + b * (k1 : 𝕜)))) / (a * b * (n +
      (k1 : 𝕜)) * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H8)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  rw [show n + (k1 : 𝕜) = -n + (k1 : 𝕜) + 2 * n by ring]
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) n = X3 at *
  generalize P.pow (d * X1) (-n + (k1 : 𝕜)) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : -n + (k1 : 𝕜) + 2 * n = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReduction_holds_complex : rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReduction.HoldsForAllExponents .complex := rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm.conditions rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm.body rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm.result rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = -n := by linear_combination hq2
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := (-n) + -1) (r := P.pow (d * I.fn .sec
      (e + f * x)) (-n) * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨⟨⟨H7, H8⟩, H9, H10⟩, mul_ne_zero (mul_ne_zero (H4) (H2)) (H3)⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H9 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      (-n))) / (a * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H7)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (d * X1) (-n) = X3 at *
  generalize P.pow (a + b * X2) n = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm_holds_complex : rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm.HoldsForAllExponents .complex := (rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm_holds_of_laws
    InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm.conditions rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm.body rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm.result rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (-1) * 2 * (n - 1) := by linear_combination 2 * hq2
  have hv1 : n - 1 ≠ 0 := fun h => H3 (by linear_combination (-2) * h)
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (a + b * I.tan
      (e + f * x)) n * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .sec (e + f * x)) (e := ((-1) * 2 * (n - 1)) + -1) (r := P.pow
      (d * I.fn .sec (e + f * x)) ((-1) * 2 * (n - 1)) * (d * I.fn .sec (e + f * x))⁻¹) 1
      (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) n * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp1.1⟩, mul_ne_zero (H2) (H3)⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H7 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H9 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) n * P.pow (d * I.fn .sec (e + f * x))
      ((-1) * 2 * (n - 1)))) / (a + b * I.tan (e + f * x)) ^ 2) hq1 ?_
  have hx1 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H7)
  have hx2 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a + b * X2) n = X3 at *
  generalize P.pow (d * X1) ((-1) * 2 * (n - 1)) = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm_holds_complex : rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm.HoldsForAllExponents .complex := (rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm_holds_of_laws
    InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion_holds_real_integer_exponents : rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate) rfl []
    (by simp [rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion, rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate]) (by simp)
    rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction_holds_complex : rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction, rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0))) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction_holds_real : rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction, rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0))) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction_holds_real_integer_exponents : rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction, rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0))) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution_holds_complex : rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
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
    rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution_holds_real : rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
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
    rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitutionNondegenerate_holds_real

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
