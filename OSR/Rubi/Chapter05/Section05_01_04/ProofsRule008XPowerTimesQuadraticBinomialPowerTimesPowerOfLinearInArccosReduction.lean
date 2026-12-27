module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.InverseSine
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter05.Section05_01_04.Lemmas
import OSR.Rubi.Chapter05.Section05_01_04.Lemmas.IntegerExponents
import OSR.SymbolicDerivative.OneIntegral
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.intValue_real_half_eq_none
open OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem Section05_01_04.rubi05_01_04_version4_16_rule008_applies_on_unit_interval : RealRuleAppliesOnUnitInterval rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond (inverseSineSampleAssignment (-3) 1 0 1) := by
  constructor
  · intro c hc
    simp only [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]
  · intro t ht
    rcases ht with ⟨hpos, hlt⟩
    have ha : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.2 hpos.le
    have hb : 0 ≤ Real.arccos t := Real.arccos_nonneg t
    envNorm [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]
    all_goals (repeat' apply And.intro) <;> linarith

/-- `rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate`, stated through its shared definition. -/
def rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate : CalculusRule := rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond

/-- counterexample: the source is defined on (0,1). With p=0 the residual asks the integer-exponent interpreter to evaluate an odd half-integer power at x=1/2. -/
theorem rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate_not_holds_real_integer_exponents : ¬ rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate.Holds .real := by
  show ¬ rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond.Holds .real
  obtain ⟨guards, source⟩ := Section05_01_04.rule_applies_near_half Section05_01_04.rubi05_01_04_version4_16_rule008_applies_on_unit_interval
  apply not_reductionHolds_of_residual_integrand_undefined _ (1/2:ℝ) guards source
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

/-- Not the exported rule: an adjusted form of `rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate` used for other variants. -/
def rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate : CalculusRule where
  id := "integration.rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.pow (.var "d") (.var "p"))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "n") (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12310
  description := "RUBI 5.1.4 #8"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:8" "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#8"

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
attribute [local simp] _root_.OSR.Rubi.Section05_01_04.real_intValue_add_one_sub_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

set_option maxHeartbeats 1600000 in
theorem rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.body (leftSummandOrSelf rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.result)
    ((rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.integrals[0]!).2) (leftFactorOfRightSummandOrOne rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g4
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep, en] at hw
    clear * - hw
    tauto)
  have hrad := one_sub_sq_mul_sq_pos hh
  have hsr0 := (Real.sqrt_pos.2 hrad).ne'
  have hB0 := hrad.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have heq : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have hfact : (env "d"+env "e"*t^2) = env "d"*(1+ -((env "c")^2*t^2)) := by rw [heq]; ring
  have hDom := hF.self_of_nhds
  invSimp [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hDP : kp<0 → env "d" ≠ 0 := by
    intro hp hz
    apply hP hp
    rw [hfact,hz,zero_mul]
  have hnpos : 0<kn := by exact_mod_cast g1
  have hM : km<0 → (env "f"*t)≠0 := by intro h; simp only [ne_eq,mul_eq_zero,not_or]; tauto
  have hrel : (km:ℝ) = -2*(kp:ℝ)-3 := by linarith only [g2]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep, en]
  case refine_6 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hP, zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arccos (env "c"*t))) (k:=kn) (by omega)]
    rw [real_zpow_add_one_of_neg_imp_ne_zero hM]
    generalize (env "f"*t)^km=M
    rw [hfact, mul_zpow]
    generalize (1+ -((env "c")^2*t^2))^kp=P
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))=V
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at hsr0 hsq ⊢
    generalize (env "d")^kp=D
    field_simp [*]
    rw [heq]
    rw [hrel]
    ring_nf
    simp only [hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus

/-- Corrected variant of `integration.rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected : CalculusRule := { rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate with
  id := "integration.rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected"
  provenance := { rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected_holds_real_integer_exponents : rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.Holds .real := rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.4 #8: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (rp : RootDefinedPowerLaws I P) (rm : RootOfProductLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.conditions
      rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.body rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.result
      rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected, rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, he2, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbcn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hbc.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hbw6 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + (-(c ^ 2 * x ^ 2))) p :=
    (hbcr4.and hbcs4).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw60 := K.ne_zero _ _ hbw6.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrm : P.powDefined d p ∧
      P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p =
        P.pow d p * P.pow (1 + (-(c ^ 2 * t ^ 2))) p := by
    have h := hbb.self_of_nhds
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) by ring] at h ⊢
    exact rm.mul _ _ _ hbcr4.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)) h
  have hme := hrm.1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hbc.self_of_nhds
    hbcs40 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  simp only [hrm.2]
  clear hba hbb hbc hbd hbcr4 hbcs4 hbw6 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W4 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize P.pow (1 + (-(c ^ 2 * t ^ 2))) p = W5 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize P.pow (f * t) (m + 1) = W6 at *
  generalize P.pow (f * t) m = W7 at *
  generalize P.pow d p = W8 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * z2 = z4 at *
  generalize hz7 : 1 + (-(c ^ 2 * t ^ 2)) = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4 hz7
  grind

theorem rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected_holds_real : rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.HoldsForAllExponents .real :=
  rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real RootDefinedPowerLaws.real RootOfProductLaws.real
    StrictOrderLaws.real

end

end OSR.Rubi
