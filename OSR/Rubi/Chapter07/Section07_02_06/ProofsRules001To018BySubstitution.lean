module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules001To021
public import OSR.SymbolicDerivative.Laws
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.InverseHyperbolicCosine
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase.HoldsIn I := by
  refine Toolkit.reduction_holds_of_constant_right_factor C rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase.conditions Toolkit.powerMOfLinearEF (Toolkit.powerOfAPlusBTimesFunction .arccosh "n" (Toolkit.linearExpression "c" "d"))
    (Toolkit.powerOfAPlusBTimesFunction .arccosh "n" (.var "c")) (by decide) (by simp [Toolkit.powerMOfLinearEF, Toolkit.linearExpression, Defined, IsDifferentiable, Expr.varList, imp_iff_not_or, or_comm]) ?_
  intro env hc t
  have hd := hc (.eq (.var "d") (.int 0)) (by simp [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase])
  norm_num [Condition.Holds, Defined, eval] at hd
  simp [Toolkit.powerOfAPlusBTimesFunction, Toolkit.linearExpression, Defined, eval, hd]

theorem rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase_holds_real_integer_exponents : rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase.Holds .real :=
  rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase_holds_complex_integer_exponents : rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase.Holds .complex :=
  rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .arccosh (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))) (.var "n")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "p") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .tanh (.var "x"))))]
  substs := [("I1", (.app1 .arccosh (.app2 .mul (.var "a") (.pow (.var "x") (.var "p")))))]
  independent := ["a", "p", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 19321
  description := "RUBI 7.2.6 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:17" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#17"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

set_option maxHeartbeats 280000 in
theorem rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_real_of_local_scale rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate.body (rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate.integrals[0]!).2 (rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate, Defined,eval,FieldInterpretation.real,hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate, Defined,eval,FieldInterpretation.real,hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g1 := hcs _ (show rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate.conditions[1]! ∈ _ by simp [rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate,rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate])
  ruleSimp [rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,ep,en] at g1
  have g2 := hcs _ (show rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate.conditions[2]! ∈ _ by simp [rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate,rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate])
  ruleSimp [rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,ep,en] at g2
  have np : (kp:ℝ) ≠ 0 := by exact_mod_cast g2
  have pn : 0<kn := by exact_mod_cast g1
  have dom := hF.self_of_nhds
  ruleSimp [rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate, leftFactorOrOne,Defined,eval,FieldInterpretation.real, ep,en] at dom
  have tz : t ≠0 := by tauto
  have az : env "a" ≠0 := by intro hz; simp [hz] at dom; linarith only [dom.1.1.2]
  have vv := mul_ne_zero az (zpow_ne_zero kp tz)
  have hu := (hasDerivAt_zpow kp t (Or.inl tz)).const_mul (env "a")
  have nn := mul_ne_zero az (mul_ne_zero np (zpow_ne_zero (kp-1) tz))
  have lo := lt_of_eventually_le_of_hasDerivAt_ne_zero hu nn (u:=1) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate, leftFactorOrOne,Defined,eval,FieldInterpretation.real, ep,en] at hw
    tauto)
  have pos : 0 < (env "a"*t^kp)^2-1 := by nlinarith only [mul_pos (sub_pos.mpr lo) (show 0<(env "a"*t^kp)+1 by linarith only [lo])]
  have hangle := (Real.hasDerivAt_arcosh lo).comp t hu
  have rn := (Real.sqrt_pos.2 pos).ne'
  have gf (w:ℝ) : eval FieldInterpretation.real (Function.update env "x" w) (rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate.substs[0]!).2 = Real.arcosh (env "a"*w^kp) := by
    ruleSimp [rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate,eval,FieldInterpretation.real,ep]
  refine ⟨((kp:ℝ)⁻¹),((Real.sqrt ((env "a"*t^kp)^2-1))⁻¹)*(env "a"*((kp:ℝ)*t^(kp-1))),?_,?_,?_,?_⟩
  · filter_upwards [hF] with w hw
    ruleSimp [rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate, leftFactorOrOne,Defined,eval,FieldInterpretation.real, ep,en] at hw ⊢
    tauto
  · rw [gf]
    apply Eventually.of_forall
    intro w
    ruleSimp [rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate, leftFactorOrOne,Defined,eval,FieldInterpretation.real, ep,en]
    omega
  · simp only [gf]
    exact hangle.congr_deriv (by ring)
  · ruleSimp [rubi07_02_06Rule017PowerOfArccoshOfXPowerOverXSubstitutionNondegenerate, leftFactorOrOne,Defined,eval,FieldInterpretation.real, ep,en, Real.tanh_eq_sinh_div_cosh, Real.sinh_arcosh lo.le, Real.cosh_arcosh lo.le]
    generalize Real.arcosh (env "a"*t^kp)^kn=B
    generalize Real.sqrt ((env "a"*t^kp)^2-1)=R at rn ⊢
    rw [zpow_eq_zpow_pred_mul_self (x:=t) (k:=kp) (fun _ => tz)]
    have nz := zpow_ne_zero (kp-1) tz
    field_simp [np,tz,az,nz,rn]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.var "x")))) (.var "n")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19063
  description := "RUBI 7.2.6 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:1" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#1"

/-- integration.rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19707
  description := "RUBI 7.2.6 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:2" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#2"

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.conditions
    rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.body rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.result rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.integrals
    rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkp : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.body →
      (k < 0 → env "a" + env "b" * Real.arcosh (env "c" + env "d" * w) ≠ 0) ∧
        1 ≤ env "c" + env "d" * w := by
    intro w h
    simp [rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
    tauto
  have h0 := (hD t hF.self_of_nhds).1
  have hu0 := Toolkit.one_lt_linear_of_eventually_one_le hne (hF.mono fun w hw => (hD w hw).2)
  have hcA : ContinuousAt (fun u : ℝ => env "a" + env "b" * Real.arcosh u)
      (env "c" + env "d" * t) :=
    continuousAt_const.add (continuousAt_const.mul (Real.hasDerivAt_arcosh hu0).continuousAt)
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      (k < 0 → env "a" + env "b" * Real.arcosh u ≠ 0) ∧ 1 ≤ u := by
    by_cases hk : k < 0
    · filter_upwards [hcA.tendsto.eventually (eventually_ne_nhds (h0 hk)),
        Ioi_mem_nhds hu0] with u hu hu1
      exact ⟨fun _ => hu, le_of_lt hu1⟩
    · filter_upwards [Ioi_mem_nhds hu0] with u hu1
      exact ⟨fun h => absurd h hk, le_of_lt hu1⟩
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, substitutedValueAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, FieldInterpretation.real, hkp, hu.2]
      exact hu.1
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.arcosh (env "c" + env "d" * t)) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkp]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.integrals.map (·.1))
            rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.substs Φ "x" w) rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, eval, FieldInterpretation.real, hkp]
      field_simp

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.conditions
    rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.body rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.result rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.integrals
    rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hlin : ∀ w, (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
      env "f" * (env "c" + env "d" * w) * (env "d")⁻¹ = env "e" + env "f" * w := by
    intro w
    field_simp
    ring
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.body →
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
        (k < 0 → env "a" + env "b" * Real.arcosh (env "c" + env "d" * w) ≠ 0) ∧
        1 ≤ env "c" + env "d" * w := by
    intro w h
    simp [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
    tauto
  obtain ⟨hm0, hA0, -⟩ := hD t hF.self_of_nhds
  have hu0 := Toolkit.one_lt_linear_of_eventually_one_le hne (hF.mono fun w hw => (hD w hw).2.2)
  have hcA : ContinuousAt (fun u : ℝ => env "a" + env "b" * Real.arcosh u)
      (env "c" + env "d" * t) :=
    continuousAt_const.add (continuousAt_const.mul (Real.hasDerivAt_arcosh hu0).continuousAt)
  have hnA : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      k < 0 → env "a" + env "b" * Real.arcosh u ≠ 0 := by
    by_cases hk : k < 0
    · filter_upwards [hcA.tendsto.eventually (eventually_ne_nhds (hA0 hk))] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  have hcf : ContinuousAt (fun u : ℝ => (env "d" * env "e" + -(env "c" * env "f")) *
      (env "d")⁻¹ + env "f" * u * (env "d")⁻¹) (env "c" + env "d" * t) := by
    fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      (m < 0 → (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
        env "f" * u * (env "d")⁻¹ ≠ 0) ∧ (k < 0 → env "a" + env "b" * Real.arcosh u ≠ 0) ∧
        1 ≤ u := by
    by_cases hmn : m < 0
    · have hv : (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
          env "f" * (env "c" + env "d" * t) * (env "d")⁻¹ ≠ 0 := by
        rw [hlin]; exact hm0 hmn
      filter_upwards [hcf.tendsto.eventually (eventually_ne_nhds hv), hnA,
        Ioi_mem_nhds hu0] with u h0 hu hu1
      exact ⟨fun _ => h0, hu, le_of_lt hu1⟩
    · filter_upwards [hnA, Ioi_mem_nhds hu0] with u hu hu1
      exact ⟨fun h => absurd h hmn, hu, le_of_lt hu1⟩
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, substitutedValueAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, hu.2.2]
      tauto
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "e" + env "f" * t) ^ m *
            (env "a" + env "b" * Real.arcosh (env "c" + env "d" * t)) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, hlin]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.integrals.map (·.1))
            rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.substs Φ "x" w) rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, eval, FieldInterpretation.real, hkm, hkp]
      field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.6 #1: rewriting as another integral. -/
theorem rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.conditions
      rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.body rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.result
      rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.integrals rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hban := chc.eventually_roots_defined_and_ne_zero_of_arccosh_affine ic hba (Or.inr (by tauto))
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + (c + d * x)) 2 := hban.1.mono fun _ h => h.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + (c + d * x)) 2 = 0 ∨ P.powDefined
    (I.root (-1 + (c + d * x)) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c + d * x)) 2 := hban.1.mono fun _ h => h.2
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c + d * x)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c + d * x)) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne_zero_of_root_ne_zero hbar2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne_zero_of_root_ne_zero hbar4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arccosh x :=
    chc.nhds _ hba.self_of_nhds hbas2u0
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arccosh x) n :=
    (((hasDerivAt_fun_comp (f := fun x => x) (chc.arccosh _ hba.self_of_nhds hbas2u0)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  clear hu1 hu2 hba hbb hbar2 hbas2 hbar4 hbas4 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c + d * t)) n = W1 at *
  generalize I.fn UnaryOperation.arccosh (c + d * t) = z1 at *
  generalize I.root (-1 + (c + d * t)) 2 = z2 at *
  generalize I.root (1 + (c + d * t)) 2 = z3 at *
  generalize hz2 : a + b * z1 = z2 at *
  field_simp

theorem rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_real : rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real

theorem rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_complex : rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 7.2.6 #2: rewriting as another integral. -/
theorem rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.conditions
      rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.body rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.result
      rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.integrals rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn1 := hcs
  have hbbn := chc.eventually_roots_defined_and_ne_zero_of_arccosh_affine ic hbb (Or.inr (by tauto))
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + (c + d * x)) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + (c + d * x)) 2 = 0 ∨ P.powDefined
    (I.root (-1 + (c + d * x)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c + d * x)) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c + d * x)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c + d * x)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arccosh x :=
    chc.nhds _ hbb.self_of_nhds hbbs3u0
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arccosh x) n :=
    (((hasDerivAt_fun_comp (f := fun x => x) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c + d * t)) n = W1 at *
  generalize I.fn UnaryOperation.arccosh (c + d * t) = z1 at *
  generalize I.root (-1 + (c + d * t)) 2 = z2 at *
  generalize I.root (1 + (c + d * t)) 2 = z3 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_real : rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real

theorem rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_complex : rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 7.2.6 #2: rewriting as another integral. -/
theorem rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase.conditions
      rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase.body rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase.result
      rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase.integrals := by
  intro env hcs t hF
  simp [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase, Toolkit.powerOfAPlusBTimesFunction, Toolkit.powerMOfLinearEF, Toolkit.linearExpression,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hd00 : d = 0 := by tauto
  simp only [hd00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb, hbc⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbc := hbb.self_of_nhds
  have hbcc := hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh c) n = W1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize I.fn UnaryOperation.arccosh c = z1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase_holds_real : rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase.HoldsForAllExponents .real :=
  rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase_holds_complex : rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi07_02_06Rule003QuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_02_06Rule003QuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.x rubi07_02_06Rule003QuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.conditions rubi07_02_06Rule003QuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.body rubi07_02_06Rule003QuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.result
      rubi07_02_06Rule003QuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.integrals rubi07_02_06Rule003QuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) ?_
        simp [evalWithPowers, show rubi07_02_06Rule003QuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi07_02_06Rule003QuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_02_06Rule003QuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution .real :=
  rubi07_02_06Rule003QuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_02_06Rule003QuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_02_06Rule003QuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_06Rule003QuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_02_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_02_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.x rubi07_02_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.conditions rubi07_02_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.body rubi07_02_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.result
      rubi07_02_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.integrals rubi07_02_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalWithPowers, show rubi07_02_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi07_02_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_02_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution .real :=
  rubi07_02_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_02_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_02_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_06Rule004LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccoshOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitution_holds_real : rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitution, rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate]) (by simp)
    rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitution_holds_real_integer_exponents : rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitution, rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate]) (by simp)
    rubi07_02_06Rule001PowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitution_holds_real : rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitution, rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate]) (by simp)
    rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitution_holds_real_integer_exponents : rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitution, rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate]) (by simp)
    rubi07_02_06Rule002LinearPowerTimesPowerOfLinearInArccoshOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting.conditions rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting.body rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting.result rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => H7 (by linear_combination h)
  have ha1 : (a * c⁻¹ + b * P.pow x n * c⁻¹)⁻¹ = c * (a + b * P.pow x n)⁻¹ := by field_simp
  simp only [ha1]
  have hn2 : a * c⁻¹ + b * P.pow x n * c⁻¹ ≠ 0 := by
    rw [show a * c⁻¹ + b * P.pow x n * c⁻¹ = ((P.pow x n
        * b + a)) / (c) by (generalize P.pow x n = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (H2)
  exact ⟨⟨⟨⟨⟨H2, H6, H2⟩, hn2⟩, H8⟩, H9⟩, trivial⟩

theorem rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting_holds_real : rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting.HoldsForAllExponents .real := rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting_holds_off_all_cuts : rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting.HoldsOffAllCuts .complex := rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting_holds_complex : rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction.conditions (undefinedAtZerosOf rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction.body rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction.excluded) rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction.result
        rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H5, H6⟩, H4⟩ := hF
  simp only [show (-1 + c + d * x ^ 2 : 𝕜) = -1 + (c + d * x ^ 2) from by ring]
  simp only [show (1 + c + d * x ^ 2 : 𝕜) = 1 + (c + d * x ^ 2) from by ring]
  have hp1 := L.shift (v := a + b * I.fn .arccosh (c + d * x ^ 2)) (e := n + -1
      * 1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (a + b * I.fn .arccosh (c + d
      * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arccosh (c + d
      * x ^ 2)) (e := n + -1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (a + b
      * I.fn .arccosh (c + d * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arccosh (c + d * x ^ 2)) (e := n + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * ((a + b
      * I.fn .arccosh (c + d * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arccosh (c + d * x ^ 2)) (e := n + -1
      * 2) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * ((a + b * I.fn .arccosh (c + d
      * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : -1 + (c + d * x ^ 2) ≠ 0 := neg_one_add_ne_zero_of_arccosh_quadratic hc (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.1.1) H3 H4 (by ring)
  have hn2 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : -1 + (c + d * x ^ 2) ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : d * x * I.root (-1 + (c + d * x ^ 2)) 2 * I.root (1 + (c + d * x ^ 2)) 2 ≠ 0 := by
    rw [show d * x * I.root (-1 + (c + d * x ^ 2)) 2 * I.root (1 + (c + d * x ^ 2)) 2 = d * x
        * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne_zero (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (hc.root _ H5).2.1) ((hc.root _ H5).2.2)))) ((L.root_ne_zero
        (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H5).1) hn4))
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨H5, H6⟩, ⟨H5, hp1.1⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2) (by ring))
      (hc.root _ H5).1), (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H5).2.1)⟩,
      hn5⟩, fun _ => FunctionHasDerivativeAt.arccosh hc H5 hn1 rfl, fun _ => FunctionHasDerivativeAt.arccosh hc H5 hn1 rfl,
      fun _ => hn1, fun _ => (hc.root _ H5).2.2⟩, ?_⟩
  have hs1 := L.root_sq (-1 + (c + d
      * x ^ 2)) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H5).1))
  refine eq_of_eq_add_mul_sub ((4 * P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * b ^ 2 * n
      * (n - 1)) / (I.root (-1 + (c + d * x ^ 2)) 2 ^ 2 * (a + I.fn .arccosh (c + d * x ^ 2)
      * b) ^ 2)) hs1 ?_
  have hs2 := L.root_sq (1 + (c + d
      * x ^ 2)) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H5).2.1))
  refine eq_of_eq_add_mul_sub ((4 * P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * b ^ 2 * n
      * (n - 1) * (c + d * x ^ 2 - 1)) / (I.root (1 + (c + d * x ^ 2)) 2 ^ 2
      * I.root (-1 + (c + d * x ^ 2)) 2 ^ 2 * (a + I.fn .arccosh (c + d * x ^ 2) * b) ^ 2)) hs2 ?_
  refine eq_of_eq_add_mul_sub ((4 * P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * b * n * (-(a * c
      * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2) - a * d * x ^ 2
      * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2 - I.fn .arccosh (c + d
      * x ^ 2) * b * c * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d
      * x ^ 2)) 2 - I.fn .arccosh (c + d * x ^ 2) * b * d * x ^ 2 * I.root (1 + (c + d
      * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2 + b * c ^ 2 * n - b * c ^ 2 + 2 * b * c * d
      * n * x ^ 2 - 2 * b * c * d * x ^ 2 + b * d ^ 2 * n * x ^ 4 - b * d ^ 2 * x ^ 4 - b
      * n + b)) / (I.root (1 + (c + d * x ^ 2)) 2 ^ 2 * I.root (-1 + (c + d * x ^ 2)) 2 ^ 2
      * (a + I.fn .arccosh (c + d * x ^ 2) * b) ^ 2 * (c + d * x ^ 2 - 1) * (c + d
      * x ^ 2 + 1))) hq1 ?_
  have hx1 : I.root (1 + (c + d
      * x ^ 2)) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H5).2.1) ((hc.root _ H5).2.2))
  have hx2 : I.root (-1 + (c + d
      * x ^ 2)) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H5).1) hn4)
  have hx3 : a + b * I.fn .arccosh (c + d * x ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx4 : 1 + (c + d * x ^ 2) ≠ 0 := (hc.root _ H5).2.2
  rw [show a + I.fn .arccosh (c + d * x ^ 2) * b = a + b * I.fn .arccosh (c + d * x ^ 2) by ring]
  rw [show c + d * x ^ 2 - 1 = -1 + (c + d * x ^ 2) by ring]
  rw [show c + d * x ^ 2 + 1 = 1 + (c + d * x ^ 2) by ring]
  generalize I.fn .arccosh (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (-1 + (c + d * x ^ 2)) 2 = X3 at *
  generalize I.root (1 + (c + d * x ^ 2)) 2 = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -1 + (c + d * x ^ 2) = D2 at *
  generalize eD3 : 1 + (c + d * x ^ 2) = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction.heads rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩⟩

theorem rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction.heads rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩⟩

theorem rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction.conditions (undefinedAtZerosOf rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction.body rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction.excluded) rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction.result
        rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H6, H7⟩, H5⟩ := hF
  simp only [show (-1 + c + d * x ^ 2 : 𝕜) = -1 + (c + d * x ^ 2) from by ring]
  simp only [show (1 + c + d * x ^ 2 : 𝕜) = 1 + (c + d * x ^ 2) from by ring]
  have hp1 := L.shift (v := a + b * I.fn .arccosh (c + d
      * x ^ 2)) (e := n + 2) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (a + b
      * I.fn .arccosh (c + d * x ^ 2)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arccosh (c + d
      * x ^ 2)) (e := n + 1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (a + b
      * I.fn .arccosh (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arccosh (c + d
      * x ^ 2)) (e := n + 2 + -1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (a + b
      * I.fn .arccosh (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arccosh (c + d
      * x ^ 2)) (e := n + 1 + -1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : n + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn3 : 4 * b ^ 2 * (n + 1) * (n + 2) ≠ 0 := by
    rw [show 4 * b ^ 2 * (n + 1) * (n + 2) = 4 * (n + 1) * (n + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ H2)
  have hn4 : -1 + (c + d * x ^ 2) ≠ 0 := neg_one_add_ne_zero_of_arccosh_quadratic hc (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.1.1) H4 H5 (by ring)
  have hn5 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : -1 + (c + d * x ^ 2) ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : 2 * b * (n + 1) * x * I.root (-1 + (c + d * x ^ 2)) 2 * I.root (1 + (c + d
      * x ^ 2)) 2 ≠ 0 := by
    rw [show 2 * b * (n + 1) * x * I.root (-1 + (c + d * x ^ 2)) 2 * I.root (1 + (c + d
        * x ^ 2)) 2 = 2 * b * x * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d
        * x ^ 2)) 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H5))
        ((L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).2.1)
        ((hc.root _ H6).2.2)))) ((L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
        (hc.root _ H6).1) hn7))) (hn1)
  refine ⟨⟨H6, hp1.1⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn3⟩, ⟨H6, hp2.1⟩,
      ⟨(Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).1),
      (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).2.1)⟩, hn8⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arccosh hc H6 hn4 rfl, fun _ => FunctionHasDerivativeAt.arccosh hc H6 hn4 rfl, fun _ => hn4,
      fun _ => (hc.root _ H6).2.2⟩, ?_⟩
  have hs1 := L.root_sq (-1 + (c + d
      * x ^ 2)) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).1))
  refine eq_of_eq_add_mul_sub ((-P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n) / I.root (-1 + (c + d
      * x ^ 2)) 2 ^ 2) hs1 ?_
  have hs2 := L.root_sq (1 + (c + d
      * x ^ 2)) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).2.1))
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (c + d
      * x ^ 2 - 1))) / (I.root (1 + (c + d * x ^ 2)) 2 ^ 2 * I.root (-1 + (c + d
      * x ^ 2)) 2 ^ 2)) hs2 ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (-(a * c
      * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2) - a * d * x ^ 2
      * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2 - I.fn .arccosh (c + d
      * x ^ 2) * b * c * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d
      * x ^ 2)) 2 - I.fn .arccosh (c + d * x ^ 2) * b * d * x ^ 2 * I.root (1 + (c + d
      * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2 + b * c ^ 2 * n + b * c ^ 2 + 2 * b * c * d
      * n * x ^ 2 + 2 * b * c * d * x ^ 2 + b * d ^ 2 * n * x ^ 4 + b * d ^ 2 * x ^ 4 - b
      * n - b))) / (b * (n + 1) * I.root (1 + (c + d * x ^ 2)) 2 ^ 2 * I.root (-1 + (c + d
      * x ^ 2)) 2 ^ 2 * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1))) hq1 ?_
  have hx1 : I.root (1 + (c + d
      * x ^ 2)) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H6).2.1) ((hc.root _ H6).2.2))
  have hx2 : I.root (-1 + (c + d
      * x ^ 2)) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H6).1) hn7)
  have hn9 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn10 : n + 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hx3 : 1 + (c + d * x ^ 2) ≠ 0 := (hc.root _ H6).2.2
  rw [show c + d * x ^ 2 - 1 = -1 + (c + d * x ^ 2) by ring]
  rw [show c + d * x ^ 2 + 1 = 1 + (c + d * x ^ 2) by ring]
  generalize I.fn .arccosh (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (-1 + (c + d * x ^ 2)) 2 = X3 at *
  generalize I.root (1 + (c + d * x ^ 2)) 2 = X4 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : n + 2 = D2 at *
  generalize eD3 : -1 + (c + d * x ^ 2) = D3 at *
  generalize eD4 : 1 + (c + d * x ^ 2) = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction.heads rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _,
        rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩⟩

theorem rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction.heads rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _,
        rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩⟩

end

end OSR.Rubi
