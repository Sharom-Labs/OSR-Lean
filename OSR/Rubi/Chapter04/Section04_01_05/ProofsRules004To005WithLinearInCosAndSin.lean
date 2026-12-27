module

public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
import Mathlib.Data.String.Basic
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:4"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19676
  description := "RUBI 4.1.5 #4"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:4" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#4"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.body (rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g1 := hc _ (show rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.conditions[1]! ∈ rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.conditions by simp [rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate])
  rnorm [rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at g1
  have ht := hF.self_of_nhds
  rnorm [rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, FieldInterpretation.real, im, i2] at ht ⊢
  let z := env "c"+env "d"*t
  let U := env "a"*Real.cos z+env "b"*Real.sin z
  let V := env "b"*Real.cos z+ -(env "a"*Real.sin z)
  have iden : env "a"^2+env "b"^2+ -V^2 = U^2 := by
    dsimp [U,V]
    linear_combination (env "a"^2+env "b"^2)*(-Real.sin_sq_add_cos_sq z)
  have hU : U ≠ 0 := ht
  have nz : env "a"^2+env "b"^2+ -V^2 ≠ 0 := by rw [iden]; exact pow_ne_zero _ hU
  have near : ∀ᶠ w in 𝓝 V, env "a"^2+env "b"^2+ -w^2 ≠ 0 :=
    (continuousAt_const.add (continuousAt_id.pow 2).neg).eventually_ne nz
  have dz := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have dV := (((Real.hasDerivAt_cos z).comp t dz).const_mul (env "b")).add
    ((((Real.hasDerivAt_sin z).comp t dz).const_mul (env "a")).neg)
  refine ⟨g1, near, _, dV, ?_⟩
  change U⁻¹ = -((env "d")⁻¹*(env "a"^2+env "b"^2+ -V^2)⁻¹*_)
  rw [iden]
  have slope : (env "b"*(-Real.sin z*(env "d"*1))+ -(env "a"*(Real.cos z*(env "d"*1)))) = -(U*env "d") := by dsimp [U]; ring
  rw [slope]
  field_simp [hU,g1]

theorem rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.Holds .complex := by
  apply substitution_holds_with_constant_factor rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.body (rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g1 := hc _ (show rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.conditions[1]! ∈ rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate.conditions by simp [rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate])
  rnorm [rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.complex, i2, im] at g1
  have ht := hF.self_of_nhds
  rnorm [rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, FieldInterpretation.complex, im, i2] at ht ⊢
  let z := env "c"+env "d"*t
  let U := env "a"*Complex.cos z+env "b"*Complex.sin z
  let V := env "b"*Complex.cos z+ -(env "a"*Complex.sin z)
  have iden : env "a"^2+env "b"^2+ -V^2 = U^2 := by
    dsimp [U,V]
    linear_combination (env "a"^2+env "b"^2)*(-Complex.sin_sq_add_cos_sq z)
  have hU : U ≠ 0 := ht
  have nz : env "a"^2+env "b"^2+ -V^2 ≠ 0 := by rw [iden]; exact pow_ne_zero _ hU
  have near : ∀ᶠ w in 𝓝 V, env "a"^2+env "b"^2+ -w^2 ≠ 0 :=
    (continuousAt_const.add (continuousAt_id.pow 2).neg).eventually_ne nz
  have dz := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have dV := (((Complex.hasDerivAt_cos z).comp t dz).const_mul (env "b")).add
    ((((Complex.hasDerivAt_sin z).comp t dz).const_mul (env "a")).neg)
  refine ⟨g1, near, _, dV, ?_⟩
  change U⁻¹ = -((env "d")⁻¹*(env "a"^2+env "b"^2+ -V^2)⁻¹*_)
  rw [iden]
  have slope : (env "b"*(-Complex.sin z*(env "d"*1))+ -(env "a"*(Complex.cos z*(env "d"*1)))) = -(U*env "d") := by dsimp [U]; ring
  rw [slope]
  field_simp [hU,g1]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate : CalculusRule :=
  { rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedForm with
    id := rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedForm.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)] ++ [.ne (.var "a") (.int 0), .ne (.var "d") (.int 0)] }

theorem rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate.Holds .complex := by
  intro env guards t source
  have ha := guards (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate])
  have hd := guards (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex] at ha hd
  let θ (v : ℂ) := env "c" + env "d"*v
  let B (v : ℂ) := env "a"*Complex.cos (θ v) + env "b"*Complex.sin (θ v)
  have nonzero : ∀ᶠ v in 𝓝 t, B v ≠ 0 := by
    filter_upwards [source] with v hv
    normalise [rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate, rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedForm, Defined, eval, FieldInterpretation.complex, B, θ] at hv ⊢
    exact hv
  refine ⟨?_, ?_⟩
  · filter_upwards [nonzero] with v hv
    normalise [rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate, rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedForm, Defined, eval, FieldInterpretation.complex, B, θ] at hv ⊢
    exact ⟨⟨ha,hd⟩,hv⟩
  · have arg : HasDerivAt θ (env "d") t := by unfold θ; simpa using (((hasDerivAt_id t).const_mul (env "d")).const_add (env "c"))
    have ds := (Complex.hasDerivAt_sin (θ t)).comp t arg
    have dc := (Complex.hasDerivAt_cos (θ t)).comp t arg
    have denom := (((dc.const_mul (env "a")).add (ds.const_mul (env "b"))).const_mul (env "a"*env "d"))
    have nz := nonzero.self_of_nhds
    have nd : env "a"*env "d"*B t ≠ 0 := mul_ne_zero (mul_ne_zero ha hd) nz
    have deriv := ds.div denom nd
    normalise [rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate,rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedForm,Defined,eval,FieldInterpretation.complex]
    simp only [Function.comp_def, div_eq_mul_inv] at deriv
    convert deriv using 1
    · funext v
      simp [θ, mul_inv_rev]
    change ((B t)^2)⁻¹ = _
    have circle := Complex.sin_sq_add_cos_sq (θ t)
    simp only [B, Pi.add_apply] at nz nd ⊢
    generalize hs : Complex.sin (θ t) = S at nz nd circle ⊢
    generalize hc : Complex.cos (θ t) = C at nz nd circle ⊢
    generalize hq : env "a"*C+env "b"*S = Q at nz nd ⊢
    field_simp [ha,hd,nz,nd]
    grobner

theorem rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate.Holds .real := by
  intro env guards t source
  have ha := guards (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate])
  have hd := guards (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.real] at ha hd
  let θ (v : ℝ) := env "c" + env "d"*v
  let B (v : ℝ) := env "a"*Real.cos (θ v) + env "b"*Real.sin (θ v)
  have nonzero : ∀ᶠ v in 𝓝 t, B v ≠ 0 := by
    filter_upwards [source] with v hv
    normalise [rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate, rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedForm, Defined, eval, FieldInterpretation.real, B, θ] at hv ⊢
    exact hv
  refine ⟨?_, ?_⟩
  · filter_upwards [nonzero] with v hv
    normalise [rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate, rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedForm, Defined, eval, FieldInterpretation.real, B, θ] at hv ⊢
    exact ⟨⟨ha,hd⟩,hv⟩
  · have arg : HasDerivAt θ (env "d") t := by unfold θ; simpa using (((hasDerivAt_id t).const_mul (env "d")).const_add (env "c"))
    have ds := (Real.hasDerivAt_sin (θ t)).comp t arg
    have dc := (Real.hasDerivAt_cos (θ t)).comp t arg
    have denom := (((dc.const_mul (env "a")).add (ds.const_mul (env "b"))).const_mul (env "a"*env "d"))
    have nz := nonzero.self_of_nhds
    have nd : env "a"*env "d"*B t ≠ 0 := mul_ne_zero (mul_ne_zero ha hd) nz
    have deriv := ds.div denom nd
    normalise [rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate,rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedForm,Defined,eval,FieldInterpretation.real]
    simp only [Function.comp_def, div_eq_mul_inv] at deriv
    convert deriv using 1
    · funext v
      simp [θ, mul_inv_rev]
    change ((B t)^2)⁻¹ = _
    have circle := Real.sin_sq_add_cos_sq (θ t)
    simp only [B, Pi.add_apply] at nz nd ⊢
    generalize hs : Real.sin (θ t) = S at nz nd circle ⊢
    generalize hc : Real.cos (θ t) = C at nz nd circle ⊢
    generalize hq : env "a"*C+env "b"*S = Q at nz nd ⊢
    field_simp [ha,hd,nz,nd]
    grobner

end

/-! Substitutions whose integrand is a monomial in two functions -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitution_holds_complex_integer_exponents : rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitution, rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate]) (by simp)
    rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitution_holds_real_integer_exponents : rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitution, rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate]) (by simp)
    rubi04_01_05Rule004OneOverLinearInCosAndSinSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedForm_holds_complex_integer_exponents : rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedForm, rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate]) (by simp)
    rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedForm_holds_real_integer_exponents : rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedForm, rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate]) (by simp)
    rubi04_01_05Rule005OneOverSquareOfLinearInCosAndSinClosedFormNondegenerate_holds_real_integer_exponents
