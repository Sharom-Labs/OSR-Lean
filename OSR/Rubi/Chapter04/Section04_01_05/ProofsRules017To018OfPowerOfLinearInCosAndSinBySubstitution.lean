module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
public import OSR.Toolkit.Sine
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter04.Section04_01.Lemmas
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.TrigExcluded

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR.Toolkit
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- Not the exported rule: an adjusted form of `rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate` used for other variants. -/
def rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate : CalculusRule := { rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy with body := (.app2 .mul (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))) (.pow (.pow (.app2 .add (.int 1) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))) }

/-- Not the exported rule: an adjusted form of `rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate` used for other variants. -/
def rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate : CalculusRule := { rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy with body := (.app2 .mul (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))) (.pow (.pow (.app2 .add (.int 1) (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1))))) (.int (-1)))) }

/-- The chart expression agrees with the original integrand when the chart exists.
X and C are respectively sin/cos or cos/sin. -/
theorem Section04_01_05.sine_cosine_powers_eq_tangent_powers {X C T a b : ℝ} {m n j : ℤ} (hc : C≠0) (xt : X=T*C)
    (trig : 1+T^2=(C^2)⁻¹) (parity : m+n=2*j) :
    X^m*(a*C+b*X)^n = T^m*(a+b*T)^n*((1+T^2)^j)⁻¹ := by
  rw [xt,show a*C+b*(T*C)=(a+b*T)*C by ring, mul_zpow, mul_zpow, trig, inv_zpow, inv_inv]
  have cp : C^m*C^n=(C^2)^j := by rw [←zpow_add₀ hc,parity,zpow_mul]; norm_num
  linear_combination T^m*(a+b*T)^n*cp

theorem rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.body (rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.integrals[0]!).2 (rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g1 := hc _ (show rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.conditions[1]! ∈ rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g1
  have g4 := hc _ (show rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.conditions[4]! ∈ rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g4
  obtain ⟨j,hj⟩ := g1
  have ej := (intValue?_eq_some_iff _ _).mp hj
  have j1 : intValue? ((env "m"+env "n"+2)*(1/2))=some (j+1) := (intValue?_eq_some_iff _ _).2 (by push_cast; linear_combination ej)
  let z := env "c"+env "d"*t
  let T := Real.tan z
  have ht := hF.self_of_nhds
  rnorm [rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,Defined,eval,FieldInterpretation.real,im,i2,hj] at ht
  have pole : Real.cos z ≠ 0 := by tauto
  obtain ⟨m,hm,dm⟩ := (show ∃ m, intValue? (env "m")=some m ∧ (m<0 → T≠0) by tauto)
  obtain ⟨n,hn,dn⟩ := (show ∃ n, intValue? (env "n")=some n ∧ (n<0 → env "a"+env "b"*T≠0) by tauto)
  have nT : m<0 → ∀ᶠ w in 𝓝 T, w≠0 := fun h => continuousAt_id.eventually_ne (dm h)
  have nB : n<0 → ∀ᶠ w in 𝓝 T, env "a"+env "b"*w≠0 := fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (dn h)
  have nz (u : ℝ) : 1+u^2 ≠ 0 := by positivity
  have nearPole : ∀ᶠ w in 𝓝 t, Real.cos (env "c"+env "d"*w)≠0 :=
    (Real.continuous_cos.continuousAt.comp (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).eventually_ne pole
  have dz := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have hT : HasDerivAt Real.tan (1+T^2) z := by
    apply (Real.hasDerivAt_tan pole).congr_deriv
    dsimp [T]; rw [Real.tan_eq_sin_div_cos, one_add_div_sq_eq_inv_sq _ _ pole (Real.sin_sq_add_cos_sq z)]; ring
  have du := hT.comp t dz
  rnorm [rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im,i2,hm,hn,hj,j1]
  refine ⟨g4, nearPole, ⟨⟨nT,nB⟩,fun _ => Filter.Eventually.of_forall nz,
    Filter.Eventually.of_forall (fun u => zpow_ne_zero _ (nz u))⟩, _, du, ?_⟩
  dsimp [T,z]
  generalize Real.tan (env "c"+env "d"*t) = y
  rw [zpow_add_one₀ (nz y)]
  field_simp [g4,nz y,zpow_ne_zero j (nz y)]

theorem rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.body (rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.integrals[0]!).2 (rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g1 := hc _ (show rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.conditions[1]! ∈ rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g1
  have g4 := hc _ (show rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.conditions[4]! ∈ rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g4
  obtain ⟨j,hj⟩ := g1
  have ej := (intValue?_eq_some_iff _ _).mp hj
  have j1 : intValue? ((env "m"+env "n"+2)*(1/2))=some (j+1) := (intValue?_eq_some_iff _ _).2 (by push_cast; linear_combination ej)
  let z := env "c"+env "d"*t
  let T := Real.cot z
  have ht := hF.self_of_nhds
  rnorm [rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,Defined,eval,FieldInterpretation.real,im,i2,hj] at ht
  have pole : Real.sin z ≠ 0 := by tauto
  obtain ⟨m,hm,dm⟩ := (show ∃ m, intValue? (env "m")=some m ∧ (m<0 → T≠0) by tauto)
  obtain ⟨n,hn,dn⟩ := (show ∃ n, intValue? (env "n")=some n ∧ (n<0 → env "b"+env "a"*T≠0) by tauto)
  have nT : m<0 → ∀ᶠ w in 𝓝 T, w≠0 := fun h => continuousAt_id.eventually_ne (dm h)
  have nB : n<0 → ∀ᶠ w in 𝓝 T, env "b"+env "a"*w≠0 := fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (dn h)
  have nz (u : ℝ) : 1+u^2 ≠ 0 := by positivity
  have nearPole : ∀ᶠ w in 𝓝 t, Real.sin (env "c"+env "d"*w)≠0 :=
    (Real.continuous_sin.continuousAt.comp (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).eventually_ne pole
  have dz := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have hT : HasDerivAt Real.cot (-(1+T^2)) z := by
    have H := (SymbolicDerivative.DerivativeLaws.real.cot z pole).hasDerivAt
    apply H.congr_deriv
    dsimp [T]; rw [Real.cot_eq_cos_div_sin, one_add_div_sq_eq_inv_sq _ _ pole (by linarith only [Real.sin_sq_add_cos_sq z])]
    norm_num [FieldInterpretation.real]
  have du := hT.comp t dz
  rnorm [rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im,i2,hm,hn,hj,j1]
  refine ⟨g4, nearPole, ⟨⟨nT,nB⟩,fun _ => Filter.Eventually.of_forall nz,
    Filter.Eventually.of_forall (fun u => zpow_ne_zero _ (nz u))⟩, _, du, ?_⟩
  dsimp [T,z]
  generalize Real.cot (env "c"+env "d"*t) = y
  rw [zpow_add_one₀ (nz y)]
  field_simp [g4,nz y,zpow_ne_zero j (nz y)]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- `rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate`, stated through its shared definition. -/
def rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate : CalculusRule := rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy

/-- counterexample: The tangent substitution has a pole at π/2 although the original input can be defined there. Express the source in its tangent chart. -/
theorem rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate_not_holds_real_integer_exponents : ¬rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.Holds .real := by
  show ¬rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy.Holds .real
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  apply Section04_01.not_holds_of_undefined_substitution (env:=(Section04_01.sampleForSubstitutionPole false)) (t:=Real.pi/2) rfl (i:=rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy.integrals[0]!) (g:=rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy.substs[0]!.2)
  · intro k hk
    simp only [rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, i0, im, i2]
  · apply Filter.Eventually.of_forall
    intro v
    rnorm [rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, im, i2, i0]
  · simp [rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy]
  · rfl
  · rnorm [rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, im, i2, i0]

/-- `rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate`, stated through its shared definition. -/
def rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate : CalculusRule := rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy

/-- counterexample: The cotangent substitution has a pole at zero although the original input can be defined there. Express the source in its cotangent chart. -/
theorem rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate_not_holds_real_integer_exponents : ¬rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerate.Holds .real := by
  show ¬rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy.Holds .real
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  apply Section04_01.not_holds_of_undefined_substitution (env:=(Section04_01.sampleForSubstitutionPole false)) (t:=0) rfl (i:=rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy.integrals[0]!) (g:=rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy.substs[0]!.2)
  · intro k hk
    simp only [rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, i0, im, i2]
  · apply Filter.Eventually.of_forall
    intro v
    rnorm [rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, im, i2, i0]
  · simp [rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy]
  · rfl
  · rnorm [rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, im, i2, i0]

end

/-! Substitutions whose integrand is a monomial in two functions -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  trig_substitution_holds_away_from_companion_zeros (by decide) (.tan A) (.cos A)
    A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl) (fun _ _ h => h) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jm, hm⟩ := exists_eq_two_mul_sub_of_half_sum_int K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.int 1) (.inv K (.var (m := "d") (by decide) (by decide))
      h0d))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "c" + env "d" * v
    have hcos : I.cos u ≠ 0 := fr.apply_linear_ne_zero_of_excludedExpressionsNonzero (o₂ := .cos) (fun _ _ => rfl) hF
    replace hF := ((definedWithPowers_excludedExpressionsNonzero I P _ _ _).1 hF).1
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, hcos, 1, 1, I.tan u, one_ne_zero, one_ne_zero, (A.tan_eq u ▸ mul_ne_zero hsin
      (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.tan u) (I.tan u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.tan u) "x" = I.tan u := (Function.update_self
      ..).trans (one_mul _)
    have fx : Function.update env "x" (1 * I.tan u) "x" = N.monomial 0 0 0 1 := (Function.update_self
      ..).trans (by simp [MonomialBases.monomial, ha, hb, ht])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + I.tan u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg I.sin hφ).trans (by
          rw [A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vsin hm (.pow (l := "n") K (.add
      (.const_mul_monomial (S.var (by decide)) vcos) (.div_factor_right (.const_mul_monomial (S.var (by decide)) vsin) (.var
      fx)) (by ring) (by ring) (by ring) (by ring)) hn (S.off "n" (by decide)))) (.pow K (.var fx)
      (S.hasIntegerValue_variable (m := "m") hm (by decide)))) (.pow K (.pow K (.add_square_var K hy ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (.add (S.hasIntegerValue_variable (m := "m") hm (by decide)) (S.hasIntegerValue_variable (m :=
      "n") hn (by decide))) (.lit 2)) (jm + 1) (by ring))) (.lit (-1)))) (by ring) (by ring) (by
      ring) (by ring)

theorem rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitution.heads rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitution.heads], fun E _ =>
    rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitution.heads rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitution.heads], fun E _ =>
    rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  trig_substitution_holds_away_from_companion_zeros (by decide) (.cot A) (.sin A)
    A.cos_ne_zero_of_sin_eq_zero (fun _ _ => rfl) (fun _ _ h => h) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jm, hm⟩ := exists_eq_two_mul_sub_of_half_sum_int K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.int (-1)) (.inv K (.var (m := "d") (by decide) (by
      decide)) h0d))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "c" + env "d" * v
    have hsin : I.sin u ≠ 0 := fr.apply_linear_ne_zero_of_excludedExpressionsNonzero (o₂ := .sin) (fun _ _ => rfl) hF
    replace hF := ((definedWithPowers_excludedExpressionsNonzero I P _ _ _).1 hF).1
    have hcos : I.cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hsin, hsin, 1, 1, (I.fn .cot) u, one_ne_zero, one_ne_zero, (A.cot_eq u ▸ mul_ne_zero
      hcos (inv_ne_zero hsin)), rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * (I.fn .cot) u) ((I.fn .cot) u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * (I.fn .cot) u) "x" = (I.fn .cot) u :=
      (Function.update_self ..).trans (one_mul _)
    have fx : Function.update env "x" (1 * (I.fn .cot) u) "x" = N.monomial 0 0 0 1 :=
      (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb, ht])
    have hq := (TrigPair.cot (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : 1 + (I.fn .cot) u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg I.cos hφ).trans (by
          rw [A.cos_eq_cot_mul_sin _ hsin]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vcos hm (.pow (l := "n") K (.add_rev
      (.div_factor_right (.const_mul_monomial (S.var (by decide)) vcos) (.var fx)) (.const_mul_monomial (S.var (by decide))
      vsin) (by ring) (by ring) (by ring) (by ring)) hn (S.off "n" (by decide)))) (.pow K (.var fx)
      (S.hasIntegerValue_variable (m := "m") hm (by decide)))) (.pow K (.pow K (.add_square_var K hy ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (.add (S.hasIntegerValue_variable (m := "m") hm (by decide)) (S.hasIntegerValue_variable (m :=
      "n") hn (by decide))) (.lit 2)) (jm + 1) (by ring))) (.lit (-1)))) (by ring) (by ring) (by
      ring) (by ring)

theorem rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitution.heads rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitution.heads], fun E _ =>
    rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitution.heads rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitution.heads], fun E _ =>
    rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

end OSR.Rubi
