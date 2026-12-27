module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules003To034
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.Substitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseSine
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:13"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .sec (.var "x"))))]
  substs := [("I1", (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.var "c") (.var "d")) (.int 0)]
  priority := 19340
  description := "RUBI 5.1.3 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:13" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#13"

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
theorem rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  apply substitutionHolds_of_chain_rule_pointwise DerivativeLaws.real rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate.body (rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate.integrals[0]!).2 (rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g3
  have bound := Toolkit.mem_open_interval_of_eventually_closed (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hw
    clear * - hw
    tauto)
  have rad := one_sub_sq_mul_sq_pos bound
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have co := Real.cos_arcsin (env "c"*t)
  rw [sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg] at co
  have si := Real.sin_arcsin bound.1.le bound.2.le
  have hh := hF.self_of_nhds
  ruleSimp [rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hd : env "d"≠0 := by intro hz; simp [hz] at he; tauto
  have hc : env "c"≠0 := by intro hz; simp [hz] at he; tauto
  have fac : env "d"+env "e"*t^2 = env "d"*(1+ -((env "c")^2*t^2)) := by rw [he]; ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, co, si, Real.tan_eq_sin_div_cos]
  case refine_6 =>
    rw [fac]
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at r0 r2 ⊢
    rw [← r2]
    finishField
  all_goals basicGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .csc (.var "x"))))]
  substs := [("I1", (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.var "c") (.var "d")) (.int 0)]
  priority := 19087
  description := "RUBI 5.1.3 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:14" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#14"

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
theorem rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  apply substitutionHolds_of_chain_rule_pointwise DerivativeLaws.real rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate.body (rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate.integrals[0]!).2 (rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g3
  have bound := Toolkit.mem_open_interval_of_eventually_closed (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hw
    clear * - hw
    tauto)
  have rad := one_sub_sq_mul_sq_pos bound
  have r0 := (Real.sqrt_pos.2 rad).ne'
  have r2 := Real.sq_sqrt rad.le
  have co := Real.sin_arccos (env "c"*t)
  rw [sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg] at co
  have si := Real.cos_arccos bound.1.le bound.2.le
  have hh := hF.self_of_nhds
  ruleSimp [rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hd : env "d"≠0 := by intro hz; simp [hz] at he; tauto
  have hc : env "c"≠0 := by intro hz; simp [hz] at he; tauto
  have fac : env "d"+env "e"*t^2 = env "d"*(1+ -((env "c")^2*t^2)) := by rw [he]; ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, co, si, Real.tan_eq_sin_div_cos]
  case refine_6 =>
    rw [fac]
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at r0 r2 ⊢
    rw [← r2]
    finishField
  all_goals basicGuard

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.3 #19: rewriting as another integral. -/
theorem rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.conditions
      rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.body rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.result
      rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, -, -⟩ := hcs
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2)) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_real : rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .real :=
  rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_complex : rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_03Rule027QuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.3 #20: rewriting as another integral. -/
theorem rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.conditions
      rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.body rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.result
      rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, -, -⟩ := hcs
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_real : rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .real :=
  rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_complex : rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_03Rule028QuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.3 #21: rewriting as the same integral. -/
theorem rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.conditions
      rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.body rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.result
      rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated_holds_real : rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.HoldsForAllExponents .real :=
  rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated_holds_complex : rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_03Rule029QuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
