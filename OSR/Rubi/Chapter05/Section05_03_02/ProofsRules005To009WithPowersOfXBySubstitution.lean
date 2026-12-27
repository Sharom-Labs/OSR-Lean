module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules005To024
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.Substitution
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19028
  description := "RUBI 5.3.2 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:5" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#5"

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
theorem rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.Holds .real := by
  apply substitutionHolds_of_chain_rule_pointwise DerivativeLaws.real rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.body (rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.integrals[0]!).2 (rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g2
  have hnn : kn ≠ 0 := by exact_mod_cast g2
  have hh := hF.self_of_nhds
  ruleSimp
    [rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, ep, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, ep, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin]
  case refine_6 =>
    rw [zpow_eq_zpow_pred_mul_self (x:=t) (k:=kn) (fun _ => by assumption)]
    finishField
  all_goals basicGuard

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19668
  description := "RUBI 5.3.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:6" "5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p.m#6"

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
theorem rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.Holds .real := by
  apply substitutionHolds_of_chain_rule_pointwise DerivativeLaws.real rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.body (rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.integrals[0]!).2 (rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  ruleSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g2
  have hnn : kn ≠ 0 := by exact_mod_cast g2
  have hh := hF.self_of_nhds
  ruleSimp
    [rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, ep, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at hh
  repeat' casesm* _ ∧ _
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ruleSimp [rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, ep, en, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin]
  case refine_6 =>
    rw [zpow_eq_zpow_pred_mul_self (x:=t) (k:=kn) (fun _ => by assumption)]
    finishField
  all_goals basicGuard

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.3.2 #5: rewriting as another integral. -/
theorem rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.conditions
      rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.body rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.result
      rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.integrals rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n) ^ 2 = 0 ∨ P.powDefined (1 + (c * P.pow x n) ^ 2)
    (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), I.arctanDefined (c * x) :=
    ((hasDerivAt_id' (P.pow t n)).const_mul _).continuousAt.eventually
      (atc.nhds _ hbb.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.arctan (c * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * x) (atc.arctan _ hbb.self_of_nhds)
      ((hasDerivAt_id' (P.pow t n)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds ((al.ne_zero _ _ hba.self_of_nhds) : P.pow t n ≠ 0))
      fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hba hbb hbc hbd hbbi h1
  generalize P.pow (a + b * I.arctan (c * P.pow t n)) p = W1 at *
  generalize I.arctan (c * P.pow t n) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (c * W2) ^ 2 = 1 + c ^ 2 * W2 ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * W2 ^ 2 = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate_holds_real : rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

/-- 5.3.2 #6: rewriting as another integral. -/
theorem rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.conditions
      rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.body rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.result
      rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.integrals rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * P.pow x n)⁻¹ ^ 2 = 0 ∨ P.powDefined
    (1 + (c * P.pow x n)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), ¬c = 0 ∧ ¬x = 0 ∨ P.powDefined (c * x) (-1) :=
    Filter.Eventually.mono (Filter.Eventually.and (Filter.Eventually.of_forall fun _ => hbba0)
      (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0))) fun _ hw => Or.inl hw
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.arctanDefined ((c * x)⁻¹) :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind)).continuousAt.eventually
      (atc.nhds _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.arctan ((c * x)⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => (c * x)⁻¹) (atc.arctan _ hbc.self_of_nhds)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind))).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0)) fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbe hbci h1
  generalize P.pow (a + b * I.arctan ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.arctan ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (c * W2)⁻¹ ^ 2 = (1 + c ^ 2 * W2 ^ 2) * ((c * W2) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * W2 ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * W2 ^ 2 = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

theorem rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate_holds_real : rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.x rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.conditions rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.body rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.result
      rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.integrals rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 2) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution))))
    (.var rfl) (by decide))

theorem rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution .real :=
  rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi
