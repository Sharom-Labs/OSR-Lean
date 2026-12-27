module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_02.StatedRules003To016
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseSine
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "m"))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .gt (.int (-2)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9532
  description := "RUBI 5.1.2 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n:10" "5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n.m#10"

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

set_option maxHeartbeats 1400000 in
theorem rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_real_integer_exponents : rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate.body (leftSummandOrSelf (leftSummandOrSelf rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate.result))
    ((rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate.integrals[0]!).2) ((rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate.integrals[1]!).2)
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g3
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en] at hw
    clear * - hw
    tauto)
  have hrad := one_sub_sq_mul_sq_pos hh
  have hsr := Real.sqrt_pos.2 hrad
  have hsr0 := hsr.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have hDom := hF.self_of_nhds
  invSimp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hmpos : 0<km := by exact_mod_cast g1
  have hnneg : kn< -2 := by exact_mod_cast g2
  have hB : (env "a"+env "b"*Real.arccos (env "c"*t)) ≠ 0 := by apply (show kn<0 → (env "a"+env "b"*Real.arccos (env "c"*t))≠0 by assumption); omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en]
  case refine_9 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero (x:=t) (m:=km) (by omega), real_zpow_add_one_of_neg_imp_ne_zero (x:=(env "a"+env "b"*Real.arccos (env "c"*t))) (m:=kn) (fun _ => hB), zpow_eq_zpow_pred_mul_self (x:=t) (k:=km) (by omega)]
    generalize t^(km-1)=P
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^kn=U
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))=V
    generalize (Real.sqrt (1+ -((env "c")^2*t^2)))=R at hsr0 hsq ⊢
    field_simp [*]
    ring_nf
    simp only [hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.2 #10: splitting into two integrals. -/
theorem rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate.conditions
      rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate.body rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate.result
      rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord2.1 _ hl1
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n * (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize P.pow t (m + (-1)) = W3 at *
  generalize P.pow t (m + 1) = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_real : rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_off_all_cuts : rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_complex : rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction_holds_complex : rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction, rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "n")) (by simp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction_holds_real : rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction, rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "n")) (by simp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction_holds_real_integer_exponents : rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction, rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "n")) (by simp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_02Rule012XPowerTimesPowerOfLinearInArccosReductionNondegenerate_holds_real_integer_exponents
