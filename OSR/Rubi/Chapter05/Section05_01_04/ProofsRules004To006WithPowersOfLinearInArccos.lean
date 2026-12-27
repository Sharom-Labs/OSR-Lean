module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules001To023WithPowersOfLinearInArccosOrArcsin
public import OSR.Toolkit.InverseSine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter05.Section05_01.Lemmas
import OSR.Rubi.Chapter05.Section05_01_04.Lemmas
import OSR.Rubi.Chapter05.Section05_01_04.Lemmas.IntegerExponents
import OSR.SymbolicDerivative.OneIntegral
import OSR.Toolkit.ChainRuleSubstitution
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

theorem Section05_01_04.rubi05_01_04_version4_16_rule004_applies_on_unit_interval : RealRuleAppliesOnUnitInterval rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCopySecond (inverseSineSampleAssignment 0 1 0 1) := by
  constructor
  · intro c hc
    simp only [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCopySecond, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]
  · intro t ht
    rcases ht with ⟨hpos, hlt⟩
    have ha : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.2 hpos.le
    have hb : 0 ≤ Real.arccos t := Real.arccos_nonneg t
    envNorm [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCopySecond, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]
    all_goals (repeat' apply And.intro) <;> linarith

/-- `rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerate`, stated through its shared definition. -/
def rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerate : CalculusRule := rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCopySecond

/-- counterexample: the source is defined on (0,1). With p=0 the residual asks the integer-exponent interpreter to evaluate an odd half-integer power at x=1/2. -/
theorem rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerate_not_holds_real_integer_exponents : ¬ rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerate.Holds .real := by
  show ¬ rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCopySecond.Holds .real
  obtain ⟨guards, source⟩ := Section05_01_04.rule_applies_near_half Section05_01_04.rubi05_01_04_version4_16_rule004_applies_on_unit_interval
  apply not_reductionHolds_of_residual_integrand_undefined _ (1/2:ℝ) guards source
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCopySecond, Defined, eval, FieldInterpretation.real, inverseSineSampleAssignment]

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

/-- Not the exported rule: an adjusted form of `rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerate` used for other variants. -/
def rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate : CalculusRule where
  id := "integration.rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.pow (.var "d") (.var "p"))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "p", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "n") (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12330
  description := "RUBI 5.1.4 #4"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:4" "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#4"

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
theorem rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate.body (leftSummandOrSelf rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate.result)
    ((rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate.integrals[0]!).2) (leftFactorOfRightSummandOrOne rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g3
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', ep, en] at hw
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
  invSimp [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', ep, en] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hDP : kp<0 → env "d" ≠ 0 := by
    intro hp hz
    apply hP hp
    rw [hfact,hz,zero_mul]
  have hnpos : 0<kn := by exact_mod_cast g1
  have he : env "e"≠0 := by assumption
  have hc : env "c"≠0 := by intro hz; rw [hz] at heq; simp at heq; exact he heq
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', ep, en]
  case refine_6 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hP, zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arccos (env "c"*t))) (k:=kn) (by omega)]
    rw [hfact, mul_zpow]
    generalize (1+ -((env "c")^2*t^2))^kp=P
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arccos (env "c"*t))=V
    generalize Real.sqrt (1+ -((env "c")^2*t^2))=R at hsr0 hsq ⊢
    generalize (env "d")^kp=D
    field_simp [*]
    rw [heq]
    ring_nf
    simp only [hsq]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

def rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate : CalculusRule :=
  { rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution with
    id := rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution.id ++ "Nondegenerate"
    result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "osrIntegral1"))
    integrals := [("osrIntegral1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.pow (.app2 .mul (.app1 .cos (.var "x")) (.app1 .sin (.var "x"))) (.int (-1)))))]
    substs := [("osrIntegral1", (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))]
    conditions := [(.eq (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.variableExpression "c") (Toolkit.integerExpression 2)) (Toolkit.variableExpression "d")) (Toolkit.variableExpression "e")) (Toolkit.integerExpression 0)), (Condition.int (Toolkit.variableExpression "n")), (.gt (Toolkit.variableExpression "n")
    (Toolkit.integerExpression 0))] ++ [.ne (.var "c") (.int 0)] }

theorem rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  apply Toolkit.substitutionHolds_of_chain_rule rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate.body (rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate.integrals[0]!).2 (rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate.substs[0]!).2 (Section05_01.leftFactorOrSelf rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env guards t source
  have hc : env "c" ≠ 0 := by
    have g := guards (.ne (.var "c") (.int 0)) (by simp [rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate])
    simpa [Condition.Holds,Defined,eval] using g
  have ng := guards (.int (.var "n")) (by simp [rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate,rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.real] at ng
  obtain ⟨n, hn⟩ := ng
  have np := guards (.gt (.var "n") (.int 0)) (by simp [rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate,rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.real] at np
  have nz : ¬ n < 0 := by
    have eq := (intValue?_eq_some_iff _ _).1 hn
    rw [eq] at np
    exact_mod_cast not_lt_of_ge np.le
  normalise [rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate,rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution,Section05_01.leftFactorOrSelf,Defined,eval,FieldInterpretation.real,hn,nz] at source ⊢
  let c := env "c"
  have bound : ∀ᶠ w in 𝓝 t, -1 ≤ c*w ∧ c*w ≤ 1 := source.1.1.and source.1.2
  obtain ⟨hl,hu⟩ := Section05_01.neg_one_lt_mul_and_lt_one_of_eventually_le hc bound
  let y := Real.arccos (c*t)
  have ht : t ≠ 0 := source.2.1.self_of_nhds
  have cy : Real.cos y = c*t := Real.cos_arccos hl.le hu.le
  have cn : Real.cos y ≠ 0 := cy ▸ mul_ne_zero hc ht
  have p : 0 < 1-(c*t)^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0 < 1+c*t)]
  have sy := Real.sin_arccos (c*t)
  have sn : Real.sin y ≠ 0 := by change Real.sin (Real.arccos _) ≠ 0; rw [sy]; exact (Real.sqrt_pos.mpr p).ne'
  have dc := (Real.hasDerivAt_arccos (ne_of_gt hl) (ne_of_lt hu)).comp t ((hasDerivAt_id' t).const_mul c)
  have ge := guards _ (show rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution.conditions[0]! ∈ rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate,rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution])
  normalise [rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitutionNondegenerate,rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution,Condition.Holds,Defined,eval,FieldInterpretation.real] at ge
  have dd : env "d" ≠ 0 := by
    intro hz
    have en : env "e" = 0 := by simpa [hz] using ge
    have h := source.2.2.self_of_nhds
    simp [hz,en] at h
  have nearCos := Real.continuous_cos.continuousAt.eventually_ne cn
  have nearSin := Real.continuous_sin.continuousAt.eventually_ne sn
  refine ⟨dd,source.1,⟨nearCos,nearSin⟩,_,dc,?_⟩
  rw [Real.cos_arccos hl.le hu.le, sy]
  have qt := source.2.2.self_of_nhds
  have sq := Real.sq_sqrt p.le
  have rootnz := (Real.sqrt_pos.mpr p).ne'
  dsimp only [c] at *
  generalize he : Real.sqrt (1-(env "c"*t)^2) = S at sq rootnz ⊢
  field_simp [dd,hc,ht,rootnz,qt]
  have qt2 : env "d" + t^2 * env "e" ≠ 0 := by simpa [mul_comm] using qt
  field_simp [qt2]
  clear * - ge sq
  grobner

end

section
open OSR OSR.Calculus

/-- Corrected variant of `integration.rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected : CalculusRule := { rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate with
  id := "integration.rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected"
  provenance := { rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected_holds_real_integer_exponents : rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected.Holds .real := rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.4 #4: lowering `n` by 1. -/
theorem rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (rp : RootDefinedPowerLaws I P) (rm : RootOfProductLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected.conditions
      rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected.body rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected.result
      rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected, rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrectedTemplate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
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
  have hbw5 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + (-(c ^ 2 * x ^ 2))) p :=
    (hbbr3.and hbbs3).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw50 := K.ne_zero _ _ hbw5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrm : P.powDefined d p ∧
      P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p =
        P.pow d p * P.pow (1 + (-(c ^ 2 * t ^ 2))) p := by
    have h := hba.self_of_nhds
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) by ring] at h ⊢
    exact rm.mul _ _ _ hbbr3.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)) h
  have hme := hrm.1
  have hg1 : ¬(-(c ^ 2 * d)) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  simp only [hrm.2]
  clear hba hbb hbc hbbr3 hbbs3 hbw5 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W4 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize P.pow (1 + (-(c ^ 2 * t ^ 2))) p = W5 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize P.pow d p = W6 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z2 = z3 at *
  generalize hz6 : 1 + (-(c ^ 2 * t ^ 2)) = z6 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3 hz6
  grind

theorem rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected_holds_real : rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected.HoldsForAllExponents .real :=
  rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopyNondegenerateCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real RootDefinedPowerLaws.real RootOfProductLaws.real
    StrictOrderLaws.real

end

end OSR.Rubi
