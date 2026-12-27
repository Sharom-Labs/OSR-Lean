module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.InverseSine
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Functions
import OSR.IntegrationFindings
import OSR.Rubi.Chapter05.Section05_01_04.Lemmas
import OSR.Rubi.Chapter05.Section05_01_04.Lemmas.IntegerExponents
import OSR.SymbolicDerivative.OneIntegral
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.NonzeroLinears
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

theorem Section05_01_04.rubi05_01_04_version4_16_rule030_applies_on_unit_interval : RealRuleAppliesOnUnitInterval rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond (inverseSineSampleAssignment (-1) (-2) 0 0) := by
  constructor
  · intro c hc
    simp only [rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]
  · intro t ht
    rcases ht with ⟨hpos, hlt⟩
    have ha : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.2 hpos.le
    have hb : 0 ≤ Real.arccos t := Real.arccos_nonneg t
    envNorm [rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]
    all_goals (repeat' apply And.intro) <;> linarith

/-- `rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate`, stated through its shared definition. -/
def rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate : CalculusRule := rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond

/-- counterexample: the source is defined on (0,1). With p=0 the residual asks the integer-exponent interpreter to evaluate an odd half-integer power at x=1/2. -/
theorem rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate_not_holds_real_integer_exponents : ¬ rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate.Holds .real := by
  show ¬ rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond.Holds .real
  obtain ⟨guards, source⟩ := Section05_01_04.rule_applies_near_half Section05_01_04.rubi05_01_04_version4_16_rule030_applies_on_unit_interval
  apply not_reductionHolds_of_residual_integrand_undefined _ (1/2:ℝ) guards source
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCopySecond, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi06_01_12Rule037XPowerTimesPowerOfSinhOfBinomialReductionCopyFirst : CalculusRule where
  id := "integration.release4173_6_1_12_r37"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m:37"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1)))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n"))) (.int (1))))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.pow (.var "n") (.int (2)))) (.pow (.var "p") (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1)))) (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))) (.pow (.var "p") (.int (-1)))) (.var "I1")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n"))) (.int (1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int (2))) (.pow (.var "n") (.int (2)))) (.pow (.var "p") (.int (2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (2))))))), ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "n")))) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  conditions := [.int (.var "m"), .int (.var "n"), .gt (.var "p") (.int (1)), .gt (.app2 .mul (.int (2)) (.var "n")) (.int (0)), .gt (.app2 .add (.var "m") (.int (1))) (.app2 .mul (.int (2)) (.var "n"))]
  independent := ["a", "b", "m", "n", "p"]
  priority := 5948
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#37", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

/-- Not the exported rule: an adjusted form of `rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate` used for other variants. -/
def rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate : CalculusRule where
  id := "integration.rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.pow (.var "d") (.var "p"))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int (-1)))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12321
  description := "RUBI 5.1.4 #30"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:30" "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#30"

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
theorem rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.body (leftSummandOrSelf rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.result)
    ((rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.integrals[0]!).2) (leftFactorOfRightSummandOrOne rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g3
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep, en] at hw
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
  invSimp [rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hDP : kp<0 → env "d" ≠ 0 := by
    intro hp hz
    apply hP hp
    rw [hfact,hz,zero_mul]
  have hV : kn<0 → (env "a"+env "b"*Real.arccos (env "c"*t))≠0 := by assumption
  have hrel : (km:ℝ) = -2*(kp:ℝ)-1 := by linarith only [g2]
  have hmrel : km = -2*kp-1 := by exact_mod_cast hrel
  have hmDom : km<0 → env "f"≠0 ∧ t≠0 := by assumption
  have hmPred : km-1<0 → env "f"≠0 ∧ t≠0 := fun h => hmDom (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', em, ep, en]
  case refine_6 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hV, zpow_eq_zpow_pred_mul_self (x:=(env "f"*t)) (k:=km) (by intro h; exact mul_ne_zero (hmPred h).1 (hmPred h).2)]
    rw [hfact]
    simp only [mul_zpow]
    have hBP := zpow_eq_zpow_pred_mul_self (x:=(1+ -((env "c")^2*t^2))) (k:=kp) (fun _ => hB0)
    rw [hBP]
    generalize (1+ -((env "c")^2*t^2))^(kp-1)=P
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^kn=U
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))=V
    generalize (env "f"*t)^(km-1)=M
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at hsr0 hsq ⊢
    rw [heq]
    by_cases hp0 : kp=0
    · subst kp
      simp at hrel ⊢
      rw [hrel]
      field_simp [*]
      ring_nf
      simp only [hsq]
      ring
    · have hdPow := zpow_eq_zpow_pred_mul_self (x:=env "d") (k:=kp) (fun h => hDP (by omega))
      rw [hdPow]
      generalize (env "d")^(kp-1)=D
      field_simp [*]
      rw [hrel]
      ring_nf
      simp only [hsq]
      ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus

/-- Corrected variant of `integration.rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected : CalculusRule := { rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate with
  id := "integration.rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected"
  provenance := { rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected_holds_real_integer_exponents : rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.Holds .real := rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.4 #30: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (rp : RootDefinedPowerLaws I P) (rm : RootOfProductLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.conditions
      rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.body rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.result
      rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected, rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrectedTemplate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, he2, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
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
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (p + (-1)) :=
    hbw6.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrm : P.powDefined d p ∧
      P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p =
        P.pow d p * P.pow (1 + (-(c ^ 2 * t ^ 2))) p := by
    have h := hbb.self_of_nhds
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) by ring] at h ⊢
    exact rm.mul _ _ _ hbcr4.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)) h
  have hme := hrm.1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbcr4.self_of_nhds hbcs4u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hd3.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hbc.self_of_nhds
    hbcs40 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n * (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (1 + (-(c ^ 2 * t ^ 2))) (p + (-1)) = P.pow (1 + (-(c ^ 2 * t ^ 2))) p /
    (1 + (-(c ^ 2 * t ^ 2))) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbw60 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbw60)).symm
  have hp3 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  simp only [hrm.2]
  clear hba hbb hbc hbd hbcr4 hbcs4 hbw6 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize P.pow (1 + (-(c ^ 2 * t ^ 2))) (p + (-1)) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W4 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize P.pow (1 + (-(c ^ 2 * t ^ 2))) p = W5 at *
  generalize P.pow (f * t) (m + (-1)) = W6 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize P.pow (f * t) m = W7 at *
  generalize P.pow d p = W8 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * z2 = z4 at *
  generalize hz7 : 1 + (-(c ^ 2 * t ^ 2)) = z7 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz4 hz7
  grind

theorem rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected_holds_real : rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected.HoldsForAllExponents .real :=
  rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionNondegenerateCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real RootDefinedPowerLaws.real RootOfProductLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
