module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules003To034
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseSine
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

theorem Section05_01_03.intValue_neg_one_add_neg_one_in_section_05_01_03 : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12329
  description := "RUBI 5.1.3 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:4" "5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m#4"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
attribute [local simp] _root_.OSR.Rubi.Section05_01_03.intValue_neg_one_add_neg_one_in_section_05_01_03

set_option maxHeartbeats 1400000 in
theorem rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.Holds .real := by
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.body rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.result ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at g2
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', en] at hw
    clear * - hw
    tauto)
  have hrad := one_sub_sq_mul_sq_pos hh
  have hsr := Real.sqrt_pos.2 hrad
  have hsr0 := hsr.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have hDom := hF.self_of_nhds
  invSimp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hR : 0 < (env "d"+env "e"*t^2) := by grind -ring
  have hR0 := (Real.sqrt_pos.2 hR).ne'
  have hRsq := Real.sq_sqrt hR.le
  have hB : kn<0 → (env "a"+env "b"*Real.arccos (env "c"*t)) ≠0 := by assumption
  refine ⟨?_,?_,?_⟩
  all_goals invSimp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', en]
  case refine_3 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hB]
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^kn=U
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))=V
    generalize (Real.sqrt (env "d"+env "e"*t^2))=D at hR0 hRsq ⊢
    generalize (Real.sqrt (1+ -((env "c")^2*t^2)))=R at hsr0 hsq ⊢
    field_simp [*]
    have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
    rw [heq] at hRsq ⊢
    ring_nf
    simp only [hRsq, hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.3 #4: closed form. -/
theorem rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions
      rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.body rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hban := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hba.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbdu0 := ic.radicand_ne_zero_of_root_ne_zero hbc.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds)
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne_zero_of_root_ne_zero hbar4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbar4.self_of_nhds hbas4u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbdu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbd0)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas40 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).fun_neg).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n * (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbar4 hbas4 hd1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz2 : a + b * z3 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real : rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_complex : rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm_holds_complex : rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm, rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm_holds_real : rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm, rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm, rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_03Rule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents
