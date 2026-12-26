module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
import Mathlib.Data.String.Basic
import OSR.IntegrationFindings
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseSine
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9607
  description := "RUBI 5.1.5 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:3" "5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m#3"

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
theorem rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.body (leftSummandOrSelf rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.result)
    ((rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.integrals[0]!).2) (_root_.OSR.Toolkit.leftFactorOfRightSummandOrOne rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g3
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, leftSummandOrSelf, _root_.OSR.Toolkit.leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en] at hw
    clear * - hw
    tauto)
  have hrad := one_sub_sq_mul_sq_pos hh
  have hsr := Real.sqrt_pos.2 hrad
  have hsr0 := hsr.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have hDom := hF.self_of_nhds
  invSimp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, leftSummandOrSelf, _root_.OSR.Toolkit.leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hnpos : 0<kn := by exact_mod_cast g1
  have hL : km<0 → (env "d"+env "e"*t) ≠ 0 := by assumption
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, leftSummandOrSelf, _root_.OSR.Toolkit.leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, en]
  case refine_6 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hL, zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arcsin (env "c"*t))) (k:=kn) (by omega)]
    generalize (env "d"+env "e"*t)^km=P
    generalize (env "a"+env "b"*Real.arcsin (env "c"*t))^(kn-1)=U
    generalize (Real.sqrt (1+ -((env "c")^2*t^2)))=R at hsr0 hsq ⊢
    field_simp [*]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.5 #3: raising `m` by 1 and lowering `n` by 1. -/
def rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions : CalculusRule := { rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate with
  id := "integration.rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:3"
  conditions := [.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)] }

theorem rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions.conditions
      rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions.body rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions.result
      rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions, rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsin (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n / (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.conditions
      rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.body rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.result
      rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate, rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions]))
    (rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions_holds_of_laws I P K ic oc)

theorem rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions_holds_real : rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions_holds_complex : rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions.HoldsForAllExponents .complex :=
  rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

theorem rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_real : rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_complex : rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_complex : rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy, rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_real : rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy, rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_real_integer_exponents : rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy, rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinReductionListCopyNondegenerate_holds_real_integer_exponents
