module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_01_01.StatedRules001To006
import Mathlib.Data.String.Basic
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.Substitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseSine
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_01Rule006PowerOfLinearInArccosSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.1 (a+b arcsin(c x))^n:6"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .sin (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1))))))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "n"]
  conditions := [.ne (.app2 .mul (.var "b") (.var "c")) (.int 0)]
  priority := 19024
  description := "RUBI 5.1.1 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.1 (a+b arcsin(c x))^n:6" "5 Inverse trig functions/5.1 Inverse sine/5.1.1 (a+b arcsin(c x))^n.m#6"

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

set_option maxHeartbeats 1000000 in
theorem rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate.Holds .real := by
  apply substitutionHolds_of_chain_rule_pointwise DerivativeLaws.real rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate.body (rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate.integrals[0]!).2 (rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g0
  have bound := Toolkit.mem_open_interval_of_eventually_closed (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hw
    clear * - hw
    tauto)
  have rad := one_sub_sq_mul_sq_pos bound
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have co := Real.sin_arccos (env "c"*t)
  rw [sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg] at co
  have si := Real.cos_arccos bound.1.le bound.2.le
  have hh := hF.self_of_nhds
  ruleSimp [rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  have hb : env "b"≠0 := by assumption
  have vok : env "a"+env "b"*Real.arccos (env "c"*t) ≠0 ∨ 0 ≤ kn := by
    by_cases hn0 : 0 ≤ kn
    · exact Or.inr hn0
    · left
      have hh : kn < 0 → env "a"+env "b"*Real.arccos (env "c"*t) ≠0 := by assumption
      exact hh (by omega)
  have phase := linear_inverse_apply_linear (env "a") (env "b") (Real.arccos (env "c"*t)) hb
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, co, si, Real.tan_eq_sin_div_cos, phase]
  case refine_6 =>
    finishField
  all_goals basicGuard

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.1 #6: rewriting as another integral. -/
theorem rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate.conditions
      rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate.body rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate.result
      rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate.integrals rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hban := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2))
    (hba.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hban.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne_zero_of_root_ne_zero hbar2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds
  have hti1 : I.sin (-(a * b⁻¹) + (a + b * I.fn UnaryOperation.arccos (c * t)) * b⁻¹) = I.root
    (1 + (-(c * t) ^ 2)) 2 := by
    rw [show -(a * b⁻¹) + (a + b * I.fn UnaryOperation.arccos (c * t)) * b⁻¹ = I.fn UnaryOperation.arccos (c * t) by
      grind]
    exact (iv.sin_arccos _ hba.self_of_nhds).trans (congrArg (fun x => I.root x 2) (by ring))
  have hu1 : ∀ᶠ x in 𝓝 (a + b * I.fn UnaryOperation.arccos (c * t)), P.powDefined x n :=
    K.defined_nhds _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) h1
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c * t) ^ 2)) hba.self_of_nhds hbas20
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).const_mul
    _).fun_neg).congr_deriv ?_
  simp only [hti1]
  clear hu1 hba hbb hbar2 hbas2 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z2 = z2 at *
  field_simp

theorem rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate_holds_real : rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real InverseFunctionValueLaws.real

theorem rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate_holds_off_all_cuts : rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex

theorem rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate_holds_complex : rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_01_01Rule006PowerOfLinearInArccosSubstitution_holds_complex : rubi05_01_01Rule006PowerOfLinearInArccosSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "c")) (.int 0))]
    (by simp [rubi05_01_01Rule006PowerOfLinearInArccosSubstitution, rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_01Rule006PowerOfLinearInArccosSubstitution])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_01Rule006PowerOfLinearInArccosSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi05_01_01Rule006PowerOfLinearInArccosSubstitution_holds_real : rubi05_01_01Rule006PowerOfLinearInArccosSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "c")) (.int 0))]
    (by simp [rubi05_01_01Rule006PowerOfLinearInArccosSubstitution, rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_01Rule006PowerOfLinearInArccosSubstitution])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_01Rule006PowerOfLinearInArccosSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_01_01Rule006PowerOfLinearInArccosSubstitution_holds_real_integer_exponents : rubi05_01_01Rule006PowerOfLinearInArccosSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "c")) (.int 0))]
    (by simp [rubi05_01_01Rule006PowerOfLinearInArccosSubstitution, rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_01Rule006PowerOfLinearInArccosSubstitution])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_01Rule006PowerOfLinearInArccosSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_01Rule006PowerOfLinearInArccosSubstitutionNondegenerate_holds_real_integer_exponents
