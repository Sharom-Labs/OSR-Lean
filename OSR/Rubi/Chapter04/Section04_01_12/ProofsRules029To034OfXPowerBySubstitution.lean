module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules027To050OfXPowerTimesSinOrCosOfBinomial
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "n") (.int 0)]
  priority := 19614
  description := "RUBI 4.1.12 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:31" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#31"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.conditions rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.body rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.result rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.integrals rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.substs := by
  apply substitution_holds_with_constant_factor rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.body (rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:𝕜) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.conditions[0]! ∈ rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate])
  have g1 := hc _ (show rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.conditions[1]! ∈ rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate])
  rnorm [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, Condition.Holds, Defined, eval, im, i2] at g0 g1
  have hf := hF.self_of_nhds
  rnorm [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, Defined, eval] at hf
  obtain ⟨⟨m,hm,dm⟩,⟨n,hn,dn⟩⟩ := hf
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  have eh : env "n"*2⁻¹ = ((m+1:ℤ):𝕜) := by push_cast; linear_combination -g0 + em
  have ih := (I.toInt?_eq _ _).2 eh
  have twice : n=(m+1)*2 := by exact_mod_cast (show (n:𝕜)=((m+1:ℤ):𝕜)*2 by rw [←en,←eh]; ring)
  have hmt : m+1 < 0 → t≠0 := fun h => dm (by omega)
  have near : m+1<0 → ∀ᶠ w in 𝓝 t, w≠0 := fun h => continuousAt_id.eventually_ne (hmt h)
  have pow2 : t^n=(t^(m+1))^2 := by rw [twice,zpow_mul]; norm_num
  have hd := hasDerivAt_zpow (m+1) t (or_iff_not_imp_left.2 (fun hh => by by_contra! h; exact hh (hmt h)))
  rnorm [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, im, i2, hm, hn, ih]
  simp only [one_div, ih, Option.some.injEq, exists_eq_left']
  refine ⟨g1, ?_, _, hd, ?_⟩
  · by_cases h : m+1<0
    · exact (near h).mono fun _ hw _ => hw
    · exact Filter.Eventually.of_forall fun _ q => (h q).elim
  rw [pow2]
  push_cast
  simp only [add_sub_cancel_right]
  have factor : (2:𝕜)*(env "n")⁻¹*((m:𝕜)+1) = 1 := by field_simp [g1]; push_cast at eh; linear_combination -2*eh
  linear_combination - (t^m * I.sin (env "a"+env "b"*(t^(m+1))^2)) * (factor)

theorem rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.Holds .real := rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.Holds .complex := rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "n") (.int 0)]
  priority := 19358
  description := "RUBI 4.1.12 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:32" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#32"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.conditions rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.body rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.result rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.integrals rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.substs := by
  apply substitution_holds_with_constant_factor rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.body (rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:𝕜) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.conditions[0]! ∈ rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate])
  have g1 := hc _ (show rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.conditions[1]! ∈ rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate])
  rnorm [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, Condition.Holds, Defined, eval, im, i2] at g0 g1
  have hf := hF.self_of_nhds
  rnorm [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, Defined, eval] at hf
  obtain ⟨⟨m,hm,dm⟩,⟨n,hn,dn⟩⟩ := hf
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  have eh : env "n"*2⁻¹ = ((m+1:ℤ):𝕜) := by push_cast; linear_combination -g0 + em
  have ih := (I.toInt?_eq _ _).2 eh
  have twice : n=(m+1)*2 := by exact_mod_cast (show (n:𝕜)=((m+1:ℤ):𝕜)*2 by rw [←en,←eh]; ring)
  have hmt : m+1 < 0 → t≠0 := fun h => dm (by omega)
  have near : m+1<0 → ∀ᶠ w in 𝓝 t, w≠0 := fun h => continuousAt_id.eventually_ne (hmt h)
  have pow2 : t^n=(t^(m+1))^2 := by rw [twice,zpow_mul]; norm_num
  have hd := hasDerivAt_zpow (m+1) t (or_iff_not_imp_left.2 (fun hh => by by_contra! h; exact hh (hmt h)))
  rnorm [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, im, i2, hm, hn, ih]
  simp only [one_div, ih, Option.some.injEq, exists_eq_left']
  refine ⟨g1, ?_, _, hd, ?_⟩
  · by_cases h : m+1<0
    · exact (near h).mono fun _ hw _ => hw
    · exact Filter.Eventually.of_forall fun _ q => (h q).elim
  rw [pow2]
  push_cast
  simp only [add_sub_cancel_right]
  have factor : (2:𝕜)*(env "n")⁻¹*((m:𝕜)+1) = 1 := by field_simp [g1]; push_cast at eh; linear_combination -2*eh
  linear_combination - (t^m * I.cos (env "a"+env "b"*(t^(m+1))^2)) * (factor)

theorem rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.Holds .real := rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.Holds .complex := rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.12 #31: rewriting as another integral. -/
theorem rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.conditions
      rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.body rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.result
      rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.integrals rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (n * 2⁻¹) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v (n * 2⁻¹)) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hd1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hal1 : P.pow t n = P.pow t (n * 2⁻¹) ^ 2 := by
    have h := (al.mul_int t (n * 2⁻¹) 2 hd1.self_of_nhds).2
    have e : n * 2⁻¹ * ((2 : ℤ) : 𝕜) = n := by
      push_cast
      field_simp
    rw [e] at h
    rw [h]
    exact zpow_ofNat _ _
  simp only [hal1]
  have hp1 : P.pow t (n * 2⁻¹) = P.pow t (n * 2⁻¹ + (-1)) * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  clear hb1 hb2 hd1 h1
  have hsc0 := fc.sq (a + b * (P.pow t (n * 2⁻¹)) ^ 2)
  generalize I.sin (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = sn1 at *
  generalize I.cos (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = cs1 at *
  generalize P.pow t (n * 2⁻¹ + (-1)) = W1 at *
  generalize P.pow t (n * 2⁻¹) = W2 at *
  simp only [hp1]
  field_simp

theorem rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_real : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_off_all_cuts : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

theorem rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_complex : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_off_all_cuts

/-- 4.1.12 #32: rewriting as another integral. -/
theorem rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.conditions
      rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.body rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.result
      rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.integrals rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (n * 2⁻¹) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v (n * 2⁻¹)) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hd1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hal1 : P.pow t n = P.pow t (n * 2⁻¹) ^ 2 := by
    have h := (al.mul_int t (n * 2⁻¹) 2 hd1.self_of_nhds).2
    have e : n * 2⁻¹ * ((2 : ℤ) : 𝕜) = n := by
      push_cast
      field_simp
    rw [e] at h
    rw [h]
    exact zpow_ofNat _ _
  simp only [hal1]
  have hp1 : P.pow t (n * 2⁻¹) = P.pow t (n * 2⁻¹ + (-1)) * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  clear hb1 hb2 hd1 h1
  have hsc0 := fc.sq (a + b * (P.pow t (n * 2⁻¹)) ^ 2)
  generalize I.sin (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = sn1 at *
  generalize I.cos (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = cs1 at *
  generalize P.pow t (n * 2⁻¹ + (-1)) = W1 at *
  generalize P.pow t (n * 2⁻¹) = W2 at *
  simp only [hp1]
  field_simp

theorem rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_real : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_off_all_cuts : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

theorem rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_complex : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.x rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.body rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.result
      rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.integrals rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution .real :=
  rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.x rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.conditions rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.body rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.result
      rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.integrals rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution .real :=
  rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution_holds_complex_integer_exponents : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution, rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution_holds_complex : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution, rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution_holds_real : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution, rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution_holds_real_integer_exponents : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution, rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution_holds_complex_integer_exponents : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution, rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution_holds_complex : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution, rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution_holds_real : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution, rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution_holds_real_integer_exponents : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution, rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_real_integer_exponents
